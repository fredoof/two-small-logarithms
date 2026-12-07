// Run in this directory with node recompute_tables.mjs.
// No packages or input tables. Radius selection and every strict comparison use integers.
function requireTrue(ok, message) {
  if (!ok) throw new Error(message);
}
function gcd(a, b) {
  while (b !== 0n) [a, b] = [b, a % b];
  return a < 0n ? -a : a;
}
function frac(n, d = 1n) {
  requireTrue(d > 0n, "denominator");
  return [n, d];
}
function plus(a, b) { return frac(a[0]*b[1] + b[0]*a[1], a[1]*b[1]); }
function times(a, b) { return frac(a[0]*b[0], a[1]*b[1]); }
function cmp(a, b) {
  const delta = a[0]*b[1] - b[0]*a[1];
  return delta < 0n ? -1 : delta > 0n ? 1 : 0;
}
function larger(a, b) { return cmp(a,b) >= 0 ? a : b; }
function simplify(a) { const g = gcd(...a); return [a[0]/g, a[1]/g]; }
function show(a) { return simplify(a).join("/"); }
function range(first,last,step=1) {
  const v=[]; for (let i=first;i<=last;i+=step) v.push(BigInt(i));
  return v;
}
function productLinear(p,c,d) {
  const q=Array(p.length+1).fill(0n);
  for(let j=0;j<p.length;j++) {q[j]+=c*p[j];q[j+1]+=d*p[j];}
  return q;
}
const grid=256n;
const inner=[...range(1,64),...range(66,256,2),...range(260,768,4)];
const outer=[...range(129,511,2),...range(512,1024,4)];
const E=frac(273n,5n);
function polys(A,d,m) {
  let w=productLinear([m,1n],m-grid,1n);
  w=productLinear(w,d*m-A*grid,d);
  return [w,productLinear(w,m,1n)];
}
function taylorNorm(p,r) {
  let z=0n;
  for(let j=p.length-1;j>=0;j--) z=z*r+(p[j]<0n?-p[j]:p[j]);
  return z;
}
function maxNorm(rows,col,r) {
  let best=0n;
  for(const row of rows) {const v=taylorNorm(row[col],r);if(v>best)best=v;}
  return best;
}
// A polynomial in nonnegative powers of x+1 with nonnegative coefficients,
// divided by x^2, is convex for x>0. Taking a maximum and adding an affine
// term preserve convexity. Thus adjacent comparisons find a minimizing radius.
function selectRadius(list,fun) {
  let lo=0,hi=list.length-1;
  requireTrue(hi>=0,"empty radius menu");
  while(lo<hi) {
    const mid=(lo+hi)>>1;
    if(cmp(fun(list[mid]),fun(list[mid+1]))<=0) hi=mid;
    else lo=mid+1;
  }
  return list[lo];
}
function maxCost(A0,A1,d,b,slab) {
  let maximum=frac(-1n);
  for(let m=1n;m<grid;m+=2n) {
    const coeff=A0===A1?[polys(A0,d,m)]:[polys(A0,d,m),polys(A1,d,m)];
    const w0=maxNorm(coeff,0,1n), v0=maxNorm(coeff,1,1n);
    const common=5n*d*d*grid**5n;
    function first(h) {
      return frac(273n*w0*maxNorm(coeff,1,h+1n),common*h*h);
    }
    function second(k) {
      return plus(frac(273n*v0*maxNorm(coeff,0,k+1n),common*k*k),
                  frac(k-m+1n,grid*b**4n));
    }
    const h=selectRadius(inner,first);
    const k=selectRadius(outer.filter(k=>k>m+1n&&k>grid-m+1n),second);
    const lhs=slab?first(h):plus(first(h),frac(1n-m,grid*b**4n));
    maximum=larger(maximum,larger(lhs,second(k)));
  }
  return simplify(maximum);
}

// Outward-rounded dyadic intervals for the optional quadratic cutoff and the
// earlier four-column norm comparison. Brackets have a fixed common scale.
const S=1n<<192n;
function down(a,b) {return a<0n?-((-a+b-1n)/b):a/b;}
function up(a,b) {return -down(-a,b);}
function rat(a,b=1n) {return [down(a*S,b),up(a*S,b)];}
function add(a,b) {return [a[0]+b[0],a[1]+b[1]];}
function neg(a) {return [-a[1],-a[0]];}
function mul(a,b) {
  const p=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];
  return [down(p.reduce((m,t)=>t<m?t:m),S),up(p.reduce((m,t)=>t>m?t:m),S)];
}
function reciprocal(a) {
  requireTrue(a[0]>0n,"reciprocal domain");
  return [down(S*S,a[1]),up(S*S,a[0])];
}
function isqrt(n) {
  requireTrue(n>=0n,"sqrt domain");
  if(n<2n)return n;
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));
  for(;;){const y=(x+n/x)/2n;if(y>=x)return x;x=y;}
}
function sqrtI(a) {return [isqrt(a[0]*S),isqrt(a[1]*S)+1n];}
function absI(a) {
  if(a[0]>=0n)return a;if(a[1]<=0n)return neg(a);
  return [0n,a[1]>-a[0]?a[1]:-a[0]];
}
function expI(k) {
  let num=1n,den=1n,l=0n,h=0n;
  for(let i=0n;i<=120n;i++){
    l+=down(S*num,den);h+=up(S*num,den);
    num*=k;den*=i+1n;
  }
  requireTrue(2n*num*S<den&&k<=61n,"exponential tail");
  return [l,h+1n];
}
function shapeCutoff(a,b,quadratic) {
  // Stationary points solve Pu^2-Hu+K=0.
  const p=quadratic?10n:6n;
  const H=(quadratic?7n:5n)*b+(quadratic?6n:4n)*a;
  const disc=H*H-12n*p*a*b;
  const rt=sqrtI(rat(disc));
  const r=rat(a,b),m=rat(a>b-a?a:b-a,b);
  let vmax=[0n,0n];
  for(const sign of [-1n,1n]){
    const u=mul(add(rat(H),mul(rat(sign),rt)),rat(1n,2n*p*b));
    requireTrue(u[0]>0n&&u[1]<S,"stationary points");
    const w=mul(u,add(rat(1n),neg(u))),v=absI(add(u,neg(r)));
    const value=quadratic?mul(mul(w,sqrtI(w)),mul(v,v)):mul(mul(u,v),sqrtI(w));
    vmax=[vmax[0]>value[0]?vmax[0]:value[0],vmax[1]>value[1]?vmax[1]:value[1]];
  }
  const weight=quadratic?mul(rat(6n**6n,4n**5n),sqrtI(rat(7n**7n,5n**5n))):
                         mul(rat(16n),sqrtI(rat(3125n,27n)));
  const k=quadratic?6n:4n;
  const T=mul(mul(expI(k),rat(b**k)),mul(weight,mul(m,vmax)));
  const edge=mul(rat(b,4n),add(add(T,reciprocal(T)),rat(-2n)));
  const floor=down(edge[0],S);
  requireTrue(floor===down(edge[1],S)&&edge[0]>S*floor,"ambiguous threshold");
  return floor+1n;
}
function emitTables(write) {
  requireTrue(isqrt(48n)===6n&&show(frac(21n,14n))==="3/2","self-test");
  requireTrue(expI(4n)[1]*5n<273n*S,"e^4 upper bound");
  let universal=frac(-1n);
  for(let j=0n;j<16n;j++)universal=larger(universal,maxCost(j,j+1n,16n,2n,true));
  const elementary=times(universal,frac(1280n,273n));
  requireTrue(cmp(universal,frac(26n))<0&&cmp(elementary,frac(120n))<0,"uniform test");
  write("Uniform coefficient "+show(universal)+" < 26");
  write("Elementary upper coefficient "+show(elementary)+" < 120");
  let rec=[];
  for(let b=2n;b<=10n;b++){
    for(let a=1n;a<b;a++){
      const d=gcd(a,b),n=maxCost(a/d,a/d,b/d,b,false);
      const price=times(n,frac(b**5n));
      const cutoff=price[0]/price[1]+1n;
      requireTrue(cmp(frac(cutoff-1n),price)<=0&&cmp(price,frac(cutoff))<0,"strict comparison");
      rec.push([Number(a),Number(b),Number(cutoff),Number(shapeCutoff(a,b,true))]);
    }
  }
  write("a b four-term-cutoff quadratic-cutoff");
  for(const row of rec)write(row.join(" "));
  write("Earlier norm estimate for (1,2): "+shapeCutoff(1n,2n,false));
  write("PASS: 16 closed ratio intervals; 45 pairs");
  return rec;
}

// Journal and preprint comparisons. The terminating dyadic enclosures below
// determine the exact floor before converting a strict real bound to an integer.
function kawashima(a,b,centered) {
  const h=centered?(a>b-a?a:b-a):b;
  const product=centered?a*(b-a):a*b;
  const exp6=expI(6n),exp18=mul(exp6,mul(exp6,exp6));
  const t=mul(exp18,rat(6912n*h**9n*product**4n));
  const lo=down(t[0],S), hi=down(t[1],S);
  requireTrue(lo===hi,"Kawashima bracket");
  return lo+1n-(centered?a:0n);
}
function sorokin(b) {
  const m=(b+1n)**2n-1n;
  return 1n+6n**(2n*m)*2n**(m+2n)*b**(m+1n);
}
const bigScale=1n<<12288n;
function bigExp(num,den) {
  // exp(num/den) via a Taylor series at 1/4096 of the argument and 12 squarings.
  const base=4096n*den;
  requireTrue(num>0n&&num<base,"range reduction");
  let l=bigScale,h=bigScale,tl=bigScale,th=bigScale;
  for(let j=1n;;j++){
    tl=down(tl*num,base*j);th=up(th*num,base*j);
    if(th<=2n){h+=2n*th;break;}
    l+=tl;h+=th;
  }
  for(let j=0;j<12;j++){l=down(l*l,bigScale);h=up(h*h,bigScale);}
  return [l,h];
}
function iroot(x,k) {
  let y=1n<<BigInt(Math.ceil(x.toString(2).length/Number(k)));
  for(;;){
    const z=((k-1n)*y+x/(y**(k-1n)))/k;
    if(z>=y){requireTrue(y**k<=x&&(y+1n)**k>x,"root bracket");return y;}
    y=z;
  }
}
function galochkin(b,allQuadratics) {
  const [c,p,q,m,k]=allQuadratics?[170n,867251n,5815n,6n,17n]:[66n,218051n,1475n,4n,11n];
  const [lo,hi]=bigExp(p*m,100n*k);
  const root=iroot((c*b**q)**m*bigScale**k,k);
  const a=down(lo*root,bigScale**2n), z=down(hi*(root+1n),bigScale**2n);
  requireTrue(a===z,"Galochkin floor bracket");
  return a+1n;
}
function emitComparisons(write,full) {
  write("a b Sorokin Kawashima-direct Kawashima-centered");
  for(const b of [2n,3n,10n]){
    const offsets=b===10n?range(1,9):b===3n?[1n,2n]:[1n];
    for(const a of offsets)write([a,b,sorokin(b),kawashima(a,b,false),kawashima(a,b,true)].join(" "));
    if(full){
      write("Galochkin four terms b="+b+" "+galochkin(b,false));
      write("Galochkin all quadratics b="+b+" "+galochkin(b,true));
    }
  }
}

emitTables(s=>console.log(s));
if(process.argv.includes("--comparisons")) emitComparisons(s=>console.log(s),true);
