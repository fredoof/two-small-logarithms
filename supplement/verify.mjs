import {readFileSync} from "node:fs";
import {comparePhysicalUnit,checkActualTransfer,describeTie} from "./transfer_tie.mjs";

// Exact ray prices. The complex floating point routine is only a source of starting disks.
// All accepted roots pass a rational Rouche inequality. Natural logarithms use dyadic intervals.
const S=1n<<128n;
function need(x,m){if(!x)throw Error(m)}
const ab=x=>x<0n?-x:x;
function gcd(x,y){
  x=ab(x);y=ab(y);if(x<y)[x,y]=[y,x];
  while(y){
    if(y>2n**96n){
      const shift=BigInt(Math.max(0,4*x.toString(16).length-42));
      let a=Number(x>>shift),b=Number(y>>shift),i=1,j=0,k=0,l=1,steps=0;
      while(b>=2048){
        const q=Math.floor(a/b),u=i-q*k,v=j-q*l;
        if(Math.max(Math.abs(u),Math.abs(v))>1000000)break;
        [a,b]=[b,a-q*b];[i,j,k,l]=[k,l,u,v];steps++;
      }
      if(steps>1){
        const u=BigInt(i)*x+BigInt(j)*y,v=BigInt(k)*x+BigInt(l)*y;
        if(u>=v&&v>=0n&&v<y&&u<=y){x=u;y=v;continue}
      }
    }
    [x,y]=[y,x%y];
  }
  return x;
}
const fl=(x,y)=>x>=0n?x/y:-((-x+y-1n)/y), ce=(x,y)=>-fl(-x,y);
function rat(x,y=1n){return [fl(x*S,y),ce(x*S,y)]}
function addI(x,y){return [x[0]+y[0],x[1]+y[1]]}
function subI(x,y){return [x[0]-y[1],x[1]-y[0]]}
function multI(x,y){let p=[x[0]*y[0],x[0]*y[1],x[1]*y[0],x[1]*y[1]];return [fl(p.reduce((a,b)=>a<b?a:b),S),ce(p.reduce((a,b)=>a>b?a:b),S)]}
function recip(x){need(x[0]>0n,"positive reciprocal");return [fl(S*S,x[1]),ce(S*S,x[0])]}
function isqrt(x){need(x>=0n,"sqrt domain");if(x<2n)return x;let a=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){const b=(a+x/a)/2n;if(b>=a)return a;a=b}}
function sqrtI(x){return [isqrt(x[0]*S),isqrt(x[1]*S)+1n]}
function logunit(n,d){
  const t=rat(n,d),t2=multI(t,t);let p=t,lo=0n,hi=0n;
  for(let j=1n;j<49n;j+=2n){lo+=fl(2n*p[0],j);hi+=ce(2n*p[1],j);p=multI(p,t2)}
  return [lo,hi+ce(2n*p[1]*S,49n*(S-t2[1]))];
}
const LOG2=logunit(1n,3n);
function logQ(n,d){
  need(n>0n&&d>0n,"positive logarithm");let k=0n;
  while(n<d){n*=2n;k--}while(n>=2n*d){d*=2n;k++}
  return addI(logunit(n-d,n+d),multI(rat(k),LOG2));
}
function logI(x){return [logQ(x[0],S)[0],logQ(x[1],S)[1]]}
const sum=a=>a.reduce((s,t)=>s+t,0n);
const W=[0n,-1n,0n,1n], NODES=[0n,1n,-1n],parts=[[-1n,0n,1n],[0n,1n,1n],[0n,-1n,1n]];
function padd(a,b){return Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]??0n)+(b[i]??0n))}
function pscale(a,x){return a.map(t=>t*x)}
function pmul(a,b){let r=Array(a.length+b.length-1).fill(0n);a.forEach((x,i)=>b.forEach((y,j)=>r[i+j]+=x*y));return r}
function deflate(p,t){let a=p.slice(1);for(let i=a.length-2;i>=0;i--)a[i]=p[i+1]+t*a[i+1];need(p[0]+t*a[0]===0n,"resonant factor");return a}
function makeGeom(K,E,G,z){
  const k=BigInt(K),e=E.map(BigInt),g=G.map(BigInt),h=sum(g)-k;
  const D=e.reduce((p,t,i)=>padd(p,pscale(parts[i],t)),[]),B=parts.map(w=>padd(D,pscale(w,-h)));
  const pairs=B.map((_,i)=>pmul(B[(i+1)%3],B[(i+2)%3])),H=pairs.reduce((p,f,i)=>padd(p,pscale(f,g[i])),[]);
  const ss=padd(pmul(B[0],pairs[0]),pairs.reduce((p,f,i)=>padd(p,pscale(pmul(parts[i],f),g[i])),[]));
  let P=padd(pmul([-BigInt(z),1n],ss),pscale(pmul(W,H),-1n)),res=[];
  for(let j=0;j<3;j++)if(g[j]+e[j]===h){P=deflate(P,NODES[j]);res.push(j)}
  need(P.length-1===7-res.length&&P.at(-1)!==0n,"point polynomial degree");
  return {k,h,e,g,D,B,ss,P,res}
}
const cm=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],ca=(a,b)=>[a[0]+b[0],a[1]+b[1]],cs=(a,b)=>[a[0]-b[0],a[1]-b[1]],cd=(a,b)=>{const d=b[0]*b[0]+b[1]*b[1];return [(a[0]*b[0]+a[1]*b[1])/d,(a[1]*b[0]-a[0]*b[1])/d]};
function startRoots(p){
  let a=p.map(Number),n=p.length-1;a=a.map(t=>t/a[n]);
  const dp=a.slice(1).map((v,i)=>v*(i+1)),value=(f,x)=>f.reduceRight((s,c)=>ca(cm(s,x),[c,0]),[0,0]);
  let v=Array.from({length:n},(_,i)=>[1.3*Math.cos(2*Math.PI*(i+.271)/n),1.3*Math.sin(2*Math.PI*(i+.271)/n)]);
  v[0]=[-a[n-1],.001];
  for(let j=0;j<300;j++){let step=0;
    for(let i=0;i<n;i++){const q=cd(value(a,v[i]),value(dp,v[i]));if(Math.hypot(...q)<1e-16)continue;
      let u=[0,0];for(let l=0;l<n;l++)if(l!==i)u=ca(u,cd([1,0],cs(v[i],v[l])));
      const h=cd(q,cs([1,0],cm(q,u)));v[i]=cs(v[i],h);step=Math.max(step,Math.hypot(...h)/(1+Math.hypot(...v[i])));
    }if(step<1e-13)break;
  }return v
}
const ciMul=(a,b)=>[(a[0]*b[0]-a[1]*b[1])/S,(a[0]*b[1]+a[1]*b[0])/S];
function ciAt(p,t){let s=[0n,0n];for(let j=p.length-1;j>=0;j--){s=ciMul(s,t);s[0]+=p[j]*S}return s}
function refine(p,z){
  const dp=p.slice(1).map((v,j)=>v*BigInt(j+1));
  let t=z.map(x=>BigInt(Math.round(x*2**36))*(S/(1n<<36n)));
  for(let j=0;j<6;j++){let a=ciAt(p,t),b=ciAt(dp,t),d=b[0]**2n+b[1]**2n;need(d>0n,"Newton seed");
    t=[t[0]-S*(a[0]*b[0]+a[1]*b[1])/d,t[1]-S*(a[1]*b[0]-a[0]*b[1])/d];
  }return t
}
// Coefficients of S^deg p(t/S + X); Taylor enclosures multiply |X|<=1/R.
function shifted(p,t){
  let a=[[p.at(-1),0n]],power=1n;
  for(let j=p.length-2;j>=0;j--){
    power*=S;let b=Array.from({length:a.length+1},()=>[0n,0n]);
    for(let i=0;i<a.length;i++){
      b[i][0]+=a[i][0]*t[0]-a[i][1]*t[1];b[i][1]+=a[i][0]*t[1]+a[i][1]*t[0];
      b[i+1][0]+=a[i][0]*S;b[i+1][1]+=a[i][1]*S;
    }
    b[0][0]+=p[j]*power;a=b;
  }return a
}
const R=1n<<78n;
const norm1=x=>ab(x[0])+ab(x[1]);
function discRange(p,t){
  const a=shifted(p,t),d=p.length-1,den=S**BigInt(d),s0=isqrt(a[0][0]**2n+a[0][1]**2n);
  let err=0n;for(let i=a.length-1;i>=1;i--)err=ce(err+norm1(a[i]),R);
  const l=fl((s0-err)*S,den);need(l>0n,"marked factor or unresolved disk");
  return [l,ce((s0+1n+err)*S,den)];
}
function isolate(p,provided){
  const v=provided||startRoots(p).map(x=>refine(p,x));
  for(let i=0;i<v.length;i++){
    for(let j=0;j<i;j++)need(ab(v[i][0]-v[j][0])>2n*S/R||ab(v[i][1]-v[j][1])>2n*S/R,"overlapping root disks");
    const a=shifted(p,v[i]),d=a.length-1;
    const left=(ab(a[1][0])>ab(a[1][1])?ab(a[1][0]):ab(a[1][1]))*R**BigInt(d-1);
    const right=a.reduce((s,q,j)=>s+(j===1?0n:norm1(q)*R**BigInt(d-j)),0n);
    need(left>right,"Rouche failure");
  }
  return v
}
function frac(a,b=1n){need(b>0n,"denominator");const g=gcd(a,b);return [a/g,b/g]}
function cmp(x,y){const d=x[0]*y[1]-y[0]*x[1];return d<0n?-1:d>0n?1:0}
const plusF=(x,y)=>frac(x[0]*y[1]+y[0]*x[1],x[1]*y[1]);
const invF=x=>frac(x[1],x[0]);
function primeBands(K,E,G,X=1024){
  const k=BigInt(K),e=E.map(BigInt),g=G.map(BigInt),h=sum(g)-k,end=BigInt(X);
  const begin=frac(k,h),A=new Map();
  function insert(t){A.set(t.join('/'),t)}
  insert(begin);insert([end,1n]);
  for(const j of [...e,...g,h,k]){
    for(let i=j/h+1n;i*k<=j*end;i++){const u=frac(i*k,j);if(cmp(u,begin)>0)insert(u)}
  }
  const a=[...A.values()].sort(cmp);let ticks=0n,bands=[];
  for(let j=1;j<a.length;j++){
    const l=a[j-1],u=a[j],[num,den]=plusF(l,u),base=2n*k*den;
    const inr=sum(e.map(t=>num*t/base))-num*h/base;
    const out=sum(g.map(t=>num*t/base))-num*k/base;
    const v=frac(k*inr,sum(e)-h),w=frac(k*out,h);
    let r=cmp(v,w)>0?v:w;if(cmp(r,u)>0)r=u;
    if(cmp(r,l)>0){
      const mass=plusF(invF(l),[-r[1],r[0]]);
      ticks+=fl(mass[0]*S,mass[1]);bands.push([l,r]);
    }
  }
  return {ticks,bands}
}
function perRoot(C,t){
  const {k,h,e,g,D,B,ss}=C;
  discRange(D,t);let l=subI(logI(discRange(ss,t)),addI(logQ(k,1n),multI(rat(h,k),logQ(h,1n))));
  for(let i=0;i<3;i++){
    const V=discRange([-NODES[i],1n],t),F=discRange(B[i],t);
    l=addI(l,multI(rat(g[i]+e[i]-h-k,k),logI(V)));
    if(g[i]!==k)l=addI(l,multI(rat(g[i]-k,k),logI(F)));
  }return l
}
function second(r){const n=r.length-2,sort=(a,b)=>a<b?-1:a>b?1:0;return [r.map(t=>t[0]).sort(sort)[n],r.map(t=>t[1]).sort(sort)[n]]}
function upperPrior(K,E,G,N){
  const k=BigInt(K),g=G.map(BigInt),h=sum(g)-k,e=sum(E.map(BigInt)),z=BigInt(N+1);
  // Leading binomials: binom(e*m,h*m) * binom((e+k)*m,k*m), since h=sum(g)-k.
  const entr=t=>multI(rat(t,k),logQ(t,k));
  const leading=subI(subI(entr(e+k),entr(e-h)),entr(h));
  const phi=addI(rat(z),sqrtI(rat(z*z-1n)));
  return subI(addI(leading,multI(rat(e,k),LOG2)),logI(phi));
}
function spectrum(K,E,G,N){
  const z=N+1,C=makeGeom(K,E,G,z),v=isolate(C.P),all=v.map(t=>perRoot(C,t));
  const idx=all.reduce((s,t,i)=>t[0]>all[s][0]?i:s,0),slow=second(all);
  const prior=upperPrior(K,E,G,N);
  need(all[idx][0]>prior[1]&&all[idx][0]>slow[1],"dominant mode not separated");
  return {roots:v,slow,principal:all[idx],prior,degree:all.length,C};
}
function margin(K,E,G,N,cap){
  const spec=spectrum(K,E,G,N),h=G.reduce((a,b)=>a+b)-K;
  const dyadic=G[1]+G[2]-Math.max(0,h-E[1])-K;
  const charge=subI(rat(BigInt(E.reduce((a,b)=>a+b)),BigInt(K)),[cap,cap]);
  return {...spec,price:addI(spec.slow,N%2?charge:subI(charge,multI(rat(BigInt(dyadic),BigInt(K)),LOG2)))};
}
function decimal(x,digits=7){const c=10n**BigInt(digits);const f=n=>(n<0n?'-':'')+(ab(n)/c)+'.'+String(ab(n)%c).padStart(digits,'0');return '['+f(fl(x[0]*c,S))+','+f(ce(x[1]*c,S))+']'}


// Finite rank certificates for the complete affine constraints (two infinity rows and resonant node rows).
const PRIME=1000003n;
function mod(x){const t=x%PRIME;return t<0n?t+PRIME:t}
function mi(x){let a=mod(x),b=PRIME-2n,v=1n;need(a>0n,"finite-field division");while(b){if(b&1n)v=mod(v*a);a=mod(a*a);b>>=1n}return v}
function mm(a,b){return a.map(r=>b[0].map((_,j)=>mod(r.reduce((x,c,i)=>x+c*b[i][j],0n))))}
function constraintRank(K,E,G,N,m=32n){
  const k=BigInt(K),z=BigInt(N+1),g=G.map(x=>BigInt(x)*m+1n),s=E.map(x=>BigInt(x)*m+4n);
  const h=-(sum(G.map(BigInt))-k)*m-4n,e=-k*m-1n,t=1n+sum(g)+h+e,d=t*(t+sum(s));
  const M=NODES.map((_,j)=>NODES.map((_,i)=>NODES.map((_,l)=>(i===l?g[j]:0n)+(i===j?s[l]+(j===l?h:0n):0n))));
  const cols=Array.from({length:9},(_,a)=>a),sumM=NODES.map((_,i)=>NODES.map((_,l)=>NODES.reduce((s,a,j)=>s+(a-z)*M[j][i][l],0n)));
  const S=NODES.map((_,i)=>cols.map(a=>(NODES[Math.floor(a/3)]-z)*M[Math.floor(a/3)][i][a%3]));
  const B=NODES.map((_,i)=>NODES.map((_,l)=>(i===l?t+sum(s):0n)-s[l]));
  const J=mm(B,S).map(r=>r.map(v=>mod(-v*mi(d))));
  const F=mm(sumM,J).map((r,i)=>r.map((x,a)=>mod(x+(NODES[Math.floor(a/3)]-z)**2n*M[Math.floor(a/3)][i][a%3])));
  const L=[F[1].map((x,a)=>mod(x-F[0][a])),F[2].map((x,a)=>mod(x-F[0][a]))];
  for(let i=0;i<3;i++)if(BigInt(G[i]+E[i])===sum(G.map(BigInt))-k){
    let row=Array(9).fill(0n), ell=s.map((x,j)=>x+(i===j?h:0n));
    for(let j=0;j<3;j++){
      const p=mm([ell],M[j])[0];
      for(let l=0;l<3;l++){
        row[3*j+l]-=p[l]*mi(z-NODES[i]);
        if(j!==i){const tmp=p[l]*mi(NODES[j]-NODES[i]);row[3*j+l]+=tmp;row[3*i+l]-=tmp;}
      }
    }
    for(let l=0;l<3;l++)row[3*i+l]-=e*ell[l]*mi(z-NODES[i]);
    L.push(row.map(mod));
  }
  let piv=[];let i=0;
  for(let j=0;j<9&&i<L.length;j++){
    let h=i;while(h<L.length&&L[h][j]===0n)h++;if(h===L.length)continue;
    [L[i],L[h]]=[L[h],L[i]];piv.push(j);let inv=mi(L[i][j]);
    for(let a=i+1;a<L.length;a++){const c=mod(L[a][j]*inv);for(let t=j;t<9;t++)L[a][t]=mod(L[a][t]-c*L[i][t]);}
    i++;
  }
  need(piv.length===L.length,"deficient constraint sample");return piv
}
function sieve(limit){let ok=Array(limit+1).fill(true),p=[];for(let i=2;i<=limit;i++)if(ok[i]){p.push(i);for(let j=i*i;j<=limit;j+=i)ok[j]=false}return p}
function arithmeticControls(){
  need(sieve(1000).every(p=>1000003%p!==0),"finite-field prime");
  let trials=0,divisions=0;
  // Direct full integer coefficients at a small mock in which a carry occurs. These
  // check the implication on all three inner shifts, not merely their leading terms.
  function pos(t,n){let v=1n;for(let j=0;j<n;j++)v*=t;return v}
  function linear(c,n){let row=Array(n+1).fill(0n),v=1n;for(let j=0;j<=n;j++){row[j]=v*pos(-c,n-j);if(j<n)v=v*BigInt(n-j)/BigInt(j+1)}return row}
  function check(order,E){
    const h=order;
    for(let i=0;i<3;i++){
      const ex=E.map((v,j)=>v-Number(i===j));
      const V=ex.reduce((p,q,j)=>pmul(p,linear(NODES[j],q)),[1n]);
      let c=1n;const der=V.slice(h).map((a,j)=>{if(j)c=c*BigInt(h+j)/BigInt(j);return c*a});
      for(const p of sieve(h)){trials++;
        if(ex.reduce((s,v)=>s+v%p,0)<h%p){need(der.every(v=>v%BigInt(p)===0n),"carry failure");divisions++;}
      }
    }
  }
  check(22,[14,27,20]);check(39,[21,42,33]);check(51,[27,54,41]);check(31,[16,32,24]);
  need(divisions>0,"vacuous carry test");return [trials,divisions];
}


function gridShapes(){
  const map=new Map();
  function keep(K,E,G){
    const s=Number([...E,...G].reduce((x,j)=>gcd(x,BigInt(j)),BigInt(K)));
    K/=s;E=E.map(j=>j/s);G=G.map(j=>j/s);
    const key=[K,...G,...E].join(':');map.set(key,{K,E,G,key});
  }
  for(let d=32;d<=64;d++)keep(32,[32,64,d],[32,32,32]);
  for(let i=0;i<=1;i++)for(let j=0;j<=2;j++)for(let d=16;d<=32;d+=2)keep(16,[16+i,32+j,d],[16,16,16]);
  for(const k of [31,47,57,63,79,95,127]){
    for(const e2 of [Math.floor((42*k+16)/32),Math.floor((8*(k+1)+3)/6),3*(k+1)/2,Math.floor((62*k+20)/40)])
      keep(k,[k+1,2*k+2,e2],[k,k,k]);
  }
  for(let j=1;j<8;j++){
    const G=[16+(j&1),16+((j>>1)&1),16+((j>>2)&1)],h=G.reduce((a,b)=>a+b)-16;
    keep(16,[h-G[0],h-G[1]+16,h-G[2]+8],G);
  }
  return [...map.values()];
}


const less=(a,b)=>cmp(a,b)<0?a:b;
const greater=(a,b)=>cmp(a,b)>0?a:b;
const negI=a=>[-a[1],-a[0]];
const shiftFraction=(a,j)=>[a[0]+BigInt(j)*a[1],a[1]];
const inverseAt=(a,j)=>[a[1],a[0]+BigInt(j)*a[1]];
const rationalDifference=(a,b)=>plusF(a,[-b[0],b[1]]);
function periodPieces(K,E,G){
  const k=BigInt(K),e=E.map(BigInt),g=G.map(BigInt),h=sum(g)-k,breaks=new Map();
  for(const s of new Set([...e,...g,h,k]))for(let j=0n;j<=s;j++){
    const v=frac(j,s);breaks.set(v.join('/'),v);
  }
  const cuts=[...breaks.values()].sort(cmp),pieces=[];
  for(let j=1;j<cuts.length;j++){
    const l=cuts[j-1],u=cuts[j],mid=plusF(l,u),den=2n*mid[1];
    const floors=b=>b*mid[0]/den;
    const a=sum(e.map(floors))-floors(h),b=sum(g.map(floors))-floors(k);
    const right=less(u,greater(frac(a,sum(e)-h),frac(b,h)));
    if(cmp(right,l)>0)pieces.push([l,right]);
  }
  return pieces;
}
function reciprocalPower(a,n){return rat(a[0]**BigInt(n),a[1]**BigInt(n))}
function tailEnclosure(a,b,M){
  const A=inverseAt(a,M),B=inverseAt(b,M);
  const delta=n=>subI(reciprocalPower(A,n),reciprocalPower(B,n));
  // Positive decreasing summand 1/(j+a)-1/(j+b), Euler--Maclaurin through B8.
  let r=logQ(A[0]*B[1],A[1]*B[0]);
  for(const [n,num,den] of [[1,1,2],[2,1,12],[4,-1,120],[6,1,252],[8,-1,240]])
    r=addI(r,multI(rat(BigInt(num),BigInt(den)),delta(n)));
  const err=2n*delta(8)[1];return [r[0]-err,r[1]+err];
}
function periodicMass(K,E,G,M=128){
  const k=BigInt(K),h=sum(G.map(BigInt))-k,all=periodPieces(K,E,G);
  let partial=rat(0n),tail=rat(0n),first=frac(0n);
  for(const [l,r] of all){
    const start=greater(l,frac(1n,h));
    if(cmp(start,r)<0)first=plusF(first,rationalDifference(invF(start),invF(r)));
    for(let j=1;j<M;j++){
      const a=inverseAt(l,j),b=inverseAt(r,j);
      partial=addI(partial,rat(a[0]*b[1]-b[0]*a[1],a[1]*b[1]));
    }
    tail=addI(tail,tailEnclosure(l,r,M));
  }
  const firstMass=frac(first[0],first[1]*k);
  const result=addI(rat(...firstMass),multI(rat(1n,k),addI(partial,tail)));
  return {mass:result,firstMass,pieces:all};
}
function periodControls(){
  need(periodicMass(2,[2,4,3],[2,2,2]).mass.every(t=>t===0n),"zero-credit control");
  // The tiled interval [0,1] sums to 1/M on the tail.
  const tail=tailEnclosure(frac(0n),frac(1n),128);const exact=rat(1n,128n);
  need(tail[0]<=exact[0]&&tail[1]>=exact[1],"telescoping tail control");
  const b=primeBands(63,[64,128,96],[63,63,63],96);
  let mass=frac(0n);for(const c of b.bands.map(([l,r])=>rationalDifference(invF(l),invF(r))).sort((a,b)=>-cmp(a,b)).slice(0,21))mass=plusF(mass,c);
  need(mass.join('/')==='232528717/3466158696',"old 21-piece control");
  const rr=[40,38,81,79].map(N=>decimal(margin(2,[2,4,3],[2,2,2],N,0n).price,10));
  need(rr[0][1]==='-'&&rr[1][1]!=='-'&&rr[2][1]==='-'&&rr[3][1]!=='-',"old spectral control");
  return {baseline_40_38_81_79:rr,first_21_exact:mass.join('/'),small_digit_checks:arithmeticControls()};
}


function shiftedDigitControl(){
  const E=[96,192,144],reports=[];
  for(const [m,p] of [[1,97],[2,127],[3,41]]){
    const h=190*m+3,ideal=E.reduce((a,e)=>a+e*m%p,0)<190*m%p;
    const shifted=[],nonzero=[];
    for(let i=0;i<3;i++){
      const top=E.map((e,j)=>e*m+4-Number(i===j));
      shifted.push(top.reduce((a,v)=>a+v%p,0)<h%p);
      let f=[1];
      for(let j=0;j<3;j++)for(let t=0;t<top[j];t++){
        const newRow=Array(f.length+1).fill(0);
        const c=Number(NODES[j]);for(let u=0;u<f.length;u++){newRow[u]=((newRow[u]-c*f[u])%p+p)%p;newRow[u+1]=f[u]}
        f=newRow;
      }
      let v=1n,units=0;
      for(let j=h;j<f.length;j++){
        if(j>h)v=v*BigInt(j)/BigInt(j-h);
        if(BigInt(f[j])*v%BigInt(p))units++;
      }
      nonzero.push(units);need(!shifted[i]||units===0,"all-coefficient prime test");
    }
    reports.push({m,p,ideal,shifted,nonzero});
  }
  need(!reports[0].ideal&&reports[0].shifted.every(Boolean),"shift into a band");
  need(reports[1].ideal&&!reports[1].shifted.every(Boolean),"shift out of a band");
  need(reports[2].ideal&&reports[2].shifted.every(Boolean),"genuine carry");
  return reports;
}


function polynomialDiscBounds(p,t,r){
  const a=shifted(p,t),den=S**BigInt(p.length-1),c=isqrt(a[0][0]**2n+a[0][1]**2n);
  let v=0n;for(let j=a.length-1;j>0;j--)v=ce(v+norm1(a[j]),r);
  return [fl((c-v)*S,den),ce((c+1n+v)*S,den)];
}
function uniformDiscs(){
  const C=makeGeom(95,[96,192,144],[95,95,95],78);
  const pairs=C.B.map((_,i)=>pmul(C.B[(i+1)%3],C.B[(i+2)%3]));
  const H=pairs.reduce((a,p,i)=>padd(a,pscale(p,C.g[i])),[]);
  const G=padd(pmul(W,H),pscale([0n,...C.ss],-1n)),F=padd(pscale(C.ss,78n),G);
  const I=padd([0n,...C.D],pscale(W,-C.h));
  const points=[[503,205],[503,-205],[-114,0],[-696,188],[-696,-188],[17,0]];
  let cells=[];
  for(const [x,y]of points){
    const t=[BigInt(x)*S/1000n,BigInt(y)*S/1000n];
    let chosen;
    for(const r of [128n,96n,64n,48n,32n]){
      const A=shifted(F,t),B=shifted(G,t),d=A.length-1;
      const lhs=isqrt(A[1][0]**2n+A[1][1]**2n)*r**BigInt(d-1);
      const rhs=A.reduce((s,q,i)=>s+((i===1?0n:norm1(q))+norm1(B[i]))*r**BigInt(d-i),0n);
      if(lhs<=rhs)continue;
      const dr=polynomialDiscBounds(C.D,t,r),ir=polynomialDiscBounds(I,t,r);
      const marked=[W,...C.B].map(p=>polynomialDiscBounds(p,t,r)[0]);
      if(dr[0]<=0n||ir[1]>=3n*dr[0]||marked.some(q=>q<=0n))continue;
      chosen={center:t.map(String),inverse_radius:String(r),dominance_ticks:String(fl((lhs-rhs)*S,lhs)),u_bound:3};break;
    }
    need(chosen,"uniform root/marked factors at "+x+","+y);cells.push(chosen);
  }
  for(let i=0;i<cells.length;i++)for(let j=0;j<i;j++){
    const a=cells[i],b=cells[j],r=BigInt(a.inverse_radius),s=BigInt(b.inverse_radius);
    const diff=a.center.map((x,i)=>ab(BigInt(x)-BigInt(b.center[i])));
    need(diff.some(t=>t>S/16n+S/r+S/s+2n),"uniform root separation");
  }
  // Sum of all seven roots = (L*z+B)/den; the six enclosed points each have |Re v|<1.
  const zero=makeGeom(95,[96,192,144],[95,95,95],0).P;
  const one=makeGeom(95,[96,192,144],[95,95,95],1).P;
  const L=zero[6]-one[6],B=-zero[6],den=zero[7];need(den>0n&&one[7]===den,"Vieta");
  const reMax=cells.reduce((total,c)=>total+BigInt(c.center[0])+ce(S,BigInt(c.inverse_radius)),0n);
  const reMin=cells.reduce((total,c)=>total+BigInt(c.center[0])-ce(S,BigInt(c.inverse_radius)),0n);
  need(L>2n*den&&((L-2n*den)*39n+B)*S>den*reMax,"large root >2z");
  need(L<4n*den&&((4n*den-L)*39n-B)*S> -den*reMin,"large root <4z");
  return {variable:"1/z in [0,1/39]",cells,vieta:[L,B,den].map(String)};
}


function detExact(A){
  let m=A.map(row=>row.slice()),n=m.length,prev=1n,sign=1n;
  for(let j=0;j<n-1;j++){
    let b=j;while(b<n&&m[b][j]===0n)b++;if(b===n)return 0n;
    if(b!==j){[m[b],m[j]]=[m[j],m[b]];sign=-sign}
    for(let i=j+1;i<n;i++)for(let l=j+1;l<n;l++){
      const t=m[i][l]*m[j][j]-m[i][j]*m[j][l];need(t%prev===0n,"Bareiss exact division");m[i][l]=t/prev;
    }prev=m[j][j];
  }return sign*m[n-1][n-1];
}
function exactRankData(){
  const C=makeGeom(95,[96,192,144],[95,95,95],80),I=padd([0n,...C.D],pscale(W,-C.h));
  const Iq=NODES.map(x=>padd(I,pscale(C.D,-x)));
  const F=NODES.flatMap((_,j)=>parts.map(p=>pmul(pmul(Iq[(j+1)%3],Iq[(j+2)%3]),p)));
  const det=detExact(F);
  need(det!==0n&&F.flat().every(v=>ab(v)<2n**28n),"polynomial basis");
  function minor(z){
    const g=[96n,96n,96n],s=[100n,196n,148n],eta=-194n,t=-1n,d=t*(t+sum(s));
    const M=NODES.map((_,j)=>NODES.map((_,i)=>s.map((v,l)=>(i===l?g[j]:0n)+(i===j?v+(l===j?eta:0n):0n))));
    const arr=NODES.map((_,i)=>NODES.map((_,j)=>(t+sum(s))*(i===j?1n:0n)-s[j]));
    const pair=[0,1].map(col=>{
      const a=NODES[0]-z,stack=NODES.map((_,i)=>a*M[0][i][col]);
      const J=NODES.map((_,i)=>-sum(arr[i].map((v,j)=>v*stack[j])));
      const c=NODES.map((_,i)=>d*a*a*M[0][i][col]+sum(NODES.map((x,j)=>(x-z)*sum(M[j][i].map((v,l)=>v*J[l])))));
      return [c[0]-c[1],c[0]-c[2]];
    });
    return pair[0][0]*pair[1][1]-pair[1][0]*pair[0][1]
  }
  let r=Array.from({length:5},(_,j)=>minor(BigInt(39+j))),diff=[];
  while(r.length){diff.push(r[0]);r=r.slice(1).map((v,j)=>v-r[j])}
  need(diff[0]!==0n&&diff.every(v=>v*diff[0]>=0n),"constraint minor for all integers z>=39");
  return {polynomial_basis_det:String(det),m1_pivots:[0,1],forward_differences:diff.map(String)};
}

function characteristic(C,representation=null){
  const P=C.P,d=P.length-1;
  function reduced(p,den=1n){
    p=p.slice();while(p.length>d&&p.at(-1)===0n)p.pop();
    for(let j=p.length-1;j>=d;j--){
      const top=p[j];p.pop();
      if(!top)continue;
      p=p.map(x=>x*P[d]);den*=P[d];
      for(let t=0;t<d;t++)p[j-d+t]-=top*P[t]
    }
    while(p.length<d)p.push(0n);
    let g=p.reduce(gcd,den);if(den<0n)g=-g;
    return [p.map(x=>x/g),den/g]
  }
  function times(a,b){return reduced(pmul(a[0],b[0]),a[1]*b[1])}
  function raised(a,k){let r=reduced([1n]);while(k){if(k%2n)r=times(r,a);k/=2n;if(k)a=times(a,a)}return r}
  function lin(c,k){
    if(k>=0n)return raised(reduced([-c,1n]),k);
    let q=P.slice(1);for(let i=q.length-2;i>=0;i--)q[i]=P[i+1]+c*q[i+1];
    return raised(reduced(q,-P[0]-c*q[0]),-k)
  }
  need(C.g.every(x=>x===C.k),"equal-outer characteristic");
  let f=raised(reduced(C.ss),C.k);for(let i=0;i<3;i++)f=times(f,lin(NODES[i],C.e[i]-C.h));
  f=reduced(f[0],f[1]*C.k**C.k*C.h**C.h);
  let cols=[f];for(let i=1;i<d;i++)cols.push(times(cols.at(-1),reduced([0n,1n])));
  const den=cols.reduce((x,q)=>x/gcd(x,q[1])*q[1],1n);
  const mat=Array.from({length:d},(_,i)=>cols.map(q=>q[0][i]*(den/q[1])));
  if(representation){representation.mat=mat;representation.den=den}
  let B=mat.map((r,i)=>r.map((_,j)=>BigInt(i===j))),co=[1n];
  for(let k=1;k<=d;k++){
    let X=B.map((_,i)=>B.map((_,j)=>mat[i].reduce((s,a,t)=>s+a*B[t][j],0n)));
    const t=X.reduce((s,r,i)=>s-r[i],0n);need(t%BigInt(k)===0n,"characteristic exact division");
    const c=t/BigInt(k);co.push(c);for(let i=0;i<d;i++)X[i][i]+=c;B=X
  }
  need(B.flat().every(x=>x===0n),"Cayley-Hamilton");
  let chi=co.reverse().map((x,i)=>x*den**BigInt(i)),ct=chi.reduce(gcd,0n);
  return chi.map(x=>x/ct)
}
function diskCount(chi,num,den){
  let p=chi.map((x,i)=>x*num**BigInt(i)*den**BigInt(chi.length-1-i));
  function recurse(c){
    let n=c.length-1;if(!n)return 0;
    const h=c[n],l=c[0];need(ab(h)!==ab(l),"Schur equality");
    if(ab(l)>ab(h))return n-recurse(c.slice().reverse());
    const y=c.slice(1).map((v,i)=>h*v-l*c[n-1-i]);
    return 1+recurse(y)
  }
  return recurse(p)
}


function spectralCertificate(saved){
  const K=95,G=[95,95,95],E=[96,192,144],cost=rat(432n,95n);
  const data=periodicMass(K,E,G),at={};
  for(const N of [38,40,77,79]){
    const C=makeGeom(K,E,G,N+1),input=saved?.at[N]?.centers.map(t=>t.map(BigInt));
    if(input)need(input.length===7,"full root set");
    const v=isolate(C.P,input),r=v.map(t=>perRoot(C,t)),slow=second(r);
    const low=N%2?cost:subI(cost,LOG2),g=addI(slow,subI(low,data.mass));
    const major=r.reduce((a,b)=>a[0]>b[0]?a:b);
    need(r.filter(t=>t[0]>multI(rat(3000n,95n),LOG2)[1]).length===1,"dominant > 2^3000");
    at[N]={point:C.P.map(String),centers:v.map(q=>q.map(String)),root_radius:"2^-78",
      root_logs:r.map(t=>decimal(t,18)),slow:decimal(slow,18),principal:decimal(major,18),
      limiting_test:decimal(g,18),dyadic:N%2?"0":"log(2)"};
    if(N===79){
      const den=2n**720n;
      function firstNumerator(test){
        let hi=den,lo=1n;while(hi-lo>1n){const mid=(hi+lo)/2n;
          if(test(multI(rat(1n,95n),logQ(mid,den))))hi=mid;else lo=mid;
        }return hi;
      }
      const l=firstNumerator(q=>q[1]>=slow[0])-1n,u=firstNumerator(q=>q[0]>slow[1]);
      const chi=characteristic(C),counts=[diskCount(chi,l,den),diskCount(chi,u,den),diskCount(chi,2n**2000n,1n)];
      need(counts.join()==="4,6,6","three spectral counts");
      const radiusPaid=addI(multI(rat(1n,95n),logQ(u,den)),subI(cost,data.mass));
      need(radiusPaid[1]+rat(2n,10n**15n)[1]<rat(-617771441605n,10n**14n)[0],"effective upper target");
      at[N].septic={coefficients:chi.map(String),radii:[l.toString()+"/2^720",u.toString()+"/2^720","2^2000"],counts,upper_circle_paid:decimal(radiusPaid,18)};
    }
  }
  return {at,period:{total_mass:decimal(data.mass,18),certified_dyadic:data.mass.map(String),den:String(S),
    first_period_exact:data.firstMass.join('/'),normalized_variable:"y=m/p",intervals:data.pieces.map(c=>c.map(t=>t.join('/')))}};
}
function physicalTransition95(){
 const p=65537,mod=x=>{need(Number.isSafeInteger(x),"unsafe modular integer");return ((x%p)+p)%p};
 need(sieve(256).every(q=>p%q),"Fermat prime trial divisions");
 function pw(x,n){let r=1;while(n){if(n%2)r=mod(r*x);x=mod(x*x);n=Math.floor(n/2)}return r}
 const inv=x=>{x=mod(x);need(x!==0,"singular mod 65537");return pw(x,p-2)};
 need(pw(3,32768)===p-1,"NTT generator");
 function ntt(a,rev){
   const n=a.length;for(let i=1,j=0;i<n;i++){let b=n>>1;while(j&b){j^=b;b>>=1}j^=b;if(i<j)[a[i],a[j]]=[a[j],a[i]]}
   for(let l=2;l<=n;l*=2){let w=pw(3,(p-1)/l);if(rev)w=inv(w);
     for(let i=0;i<n;i+=l){let t=1;for(let j=0;j<l/2;j++){const u=a[i+j],v=mod(a[i+j+l/2]*t);
       a[i+j]=mod(u+v);a[i+j+l/2]=mod(u-v);t=mod(t*w)}}}
   if(rev){const d=inv(n);for(let i=0;i<n;i++)a[i]=mod(a[i]*d)}
 }
 function conv(a,b){
   let m=1;const len=a.length+b.length-1;while(m<len)m*=2;need(m<=65536,"NTT degree");
   const u=Array(m).fill(0),v=Array(m).fill(0);a.forEach((x,i)=>u[i]=x);b.forEach((x,i)=>v[i]=x);
   ntt(u,false);ntt(v,false);for(let i=0;i<m;i++)u[i]=mod(u[i]*v[i]);ntt(u,true);return u.slice(0,len)
 }
 need(conv([1,2,3],[4,5]).join()==="4,13,22,15","NTT control");
 const inverses=[0,1];for(let i=2;i<50000;i++)inverses[i]=mod(-Math.floor(p/i)*inverses[p%i]);
 function bin(e,minus){let c=1,r=[];for(let i=0;i<=e;i++){r.push(minus&&((e-i)%2)?mod(-c):c);c=mod(c*(e-i));c=mod(c*inverses[i+1])}return r}
 function fac(es){return Array(es[0]).fill(0).concat(conv(bin(es[1],true),bin(es[2],false)))}
 function der(q,k){let c=1;return q.slice(k).map((v,i)=>{if(i)c=mod(mod(c*(i+k))*inverses[i]);return mod(c*v)})}
 function physical(m){
   const n=95*m,h=190*m+3,d=432*m+10,K=d+n,z=80,ss=[96,192,144].map(e=>e*m+4);
   const A=inverses.slice(0,K+1),B=A.map((t,i)=>i%2?mod(2*t):0),AB=conv(A,B).slice(0,K+1);
   const series=[A,B,AB],gf=series.map(r=>{let v=0;return r.slice(0,d+1).map(x=>v=mod(z*v+x))});
   let row=[];const inn=[0,1,2].map(i=>der(fac(ss.map((e,l)=>e-Number(i===l))),h));
   for(let j=0;j<3;j++){
     const U=fac(ss.map((_,l)=>n+1-Number(j===l)));
     for(let i=0;i<3;i++){const Q=der(conv(U,inn[i]),n);need(Q.length===d+1,"physical degree");
       for(const f of series){const prod=conv(Q.slice().reverse(),f);
         for(let a=1;a<=n;a++)need(prod[d+a]===0,"unpaid contact")}
       row.push([Q.reduceRight((s,x)=>mod(z*s+x),0),...gf.map(g=>Q.reduce((s,x,k)=>mod(s+x*g[k]),0))])
     }
   }return row;
 }
 const nodes=[0,1,-1];
 function prod(A,B){return A.map(row=>B[0].map((_,j)=>mod(row.reduce((a,x,k)=>a+x*B[k][j],0))))}
 function unit(w,c){
   const s=w.slice(0,3),g=w.slice(3,6),h=w[6],e=w[7],t=1+g.reduce((a,b)=>a+b)+e+h,ss=s.reduce((a,b)=>a+b);
   const D=inv(t*(t+ss)),M=nodes.map((_,j)=>nodes.map((_,i)=>nodes.map((_,l)=>mod((i===l?g[j]:0)+(i===j?s[l]+(j===l?h:0):0)))));
   const stack=nodes.map((_,i)=>Array.from({length:9},(_,k)=>mod((nodes[Math.floor(k/3)]-80)*M[Math.floor(k/3)][i][k%3])));
   const J=prod(nodes.map((_,i)=>nodes.map((_,l)=>mod(-D*((i===l?t+ss:0)-s[l])))),stack);
   let sl,off;
   if((c>=3&&c<=5)||c===7){
     const a=c===7?80:nodes[c-3];sl=nodes.map((_,i)=>nodes.map((_,l)=>Number(i===l)));off=sl.map(row=>row.map(x=>mod(-a*x)));
   }else{
     const f=inv(1+ss+h),moving=c===6;
     sl=nodes.map((_,i)=>s.map((v,l)=>mod(f*v-Number(moving&&i===l))));
     off=nodes.map((a,i)=>s.map((v,l)=>mod(-nodes[l]*v*f+(i===l?a-(moving?0:nodes[c]):0))));
   }
   const base=prod(sl,J),matrix=Array.from({length:9},(_,r)=>base[r%3].map((x,j)=>mod(x+(Math.floor(j/3)===Math.floor(r/3)?off[r%3][j%3]+nodes[Math.floor(r/3)]*sl[r%3][j%3]:0))));
   return matrix
 }
 function solve(A,B,doSolve){
   const m=A.map((r,i)=>r.concat(B[i])),w=A[0].length;
   let rank=0;
   for(let j=0;j<w&&rank<m.length;j++){let i=rank;while(i<m.length&&!m[i][j])i++;
     if(i===m.length)continue;[m[i],m[rank]]=[m[rank],m[i]];
     const z=inv(m[rank][j]);m[rank]=m[rank].map(a=>mod(z*a));
     for(let l=0;l<m.length;l++)if(l!==rank){const c=m[l][j];m[l]=m[l].map((x,k)=>mod(x-c*m[rank][k]))}rank++;
   }
   if(!doSolve)return rank;
   need(rank===w,"inverse modular unit");const result=m.map(row=>row.slice(w));need(JSON.stringify(prod(A,result))===JSON.stringify(B),"modular inverse replay");return result
 }
  function constraints(w,Z){
    const s=w.slice(0,3),g=w.slice(3,6),h=w[6],e=w[7],t=1+g.reduce((a,b)=>a+b)+h+e,ss=s.reduce((a,b)=>a+b);
    const dj=inv(t*(t+ss)),ms=nodes.map((_,j)=>nodes.map((_,i)=>nodes.map((_,l)=>mod((i===l?g[j]:0)+(i===j?s[l]+(i===l?h:0):0)))));
    for(let col=0;col<4;col++){
      const mY=nodes.map((_,j)=>nodes.map((_,i)=>ms[j][i].reduce((x,v,l)=>mod(x+v*Z[3*j+l][col]),0)));
      const rhs=nodes.map((_,i)=>nodes.reduce((v,a,j)=>mod(v+(a-80)*mY[j][i]),0));
      const J=nodes.map((_,i)=>mod(-dj*mod(rhs.reduce((v,x,l)=>mod(v+((i===l?t+ss:0)-s[l])*x),0))));
      const c=nodes.map((_,i)=>nodes.reduce((v,a,j)=>mod(v+(a-80)*mod(ms[j][i].reduce((b,x,l)=>mod(b+x*J[l]),0)+(a-80)*mY[j][i])),0));
      need(c[0]===c[1]&&c[0]===c[2],"physical constraints");
    }
  }
 const m=32,weights=m=>[96*m+4,192*m+4,144*m+4,95*m+1,95*m+1,95*m+1,-190*m-4,-95*m-1];
 const w=weights(m),X=physical(m),Y=physical(m+1);
 constraints(weights(m),X);constraints(weights(m+1),Y);
 need(solve(X,X.map(()=>[]),false)===4&&solve(Y,Y.map(()=>[]),false)===4,"rational rank sample");
 let V=X,steps=0;
 for(const [c,d]of [[7,-95],[0,96],[1,192],[2,144],[3,95],[6,-190],[4,95],[5,95]])
   for(let j=0;j<Math.abs(d);j++){if(d<0)w[c]--;const U=unit(w,c);
     comparePhysicalUnit(w,c,d,80,U);
     V=d<0?solve(U,V,true):prod(U,V);if(d>0)w[c]++;steps++}
 need(w.join()===weights(m+1).join()&&JSON.stringify(V)===JSON.stringify(Y),"septic physical transition");
 return {prime:p,orders:[32,33],steps,rank:4,contact:[3040,3135],entries:36};
}



function oldStopping(){
  const ns=Array.from({length:79},(_,i)=>i+1).filter(n=>n%2===1||n<=38);
  const counts={even:[0,0,0,0,0,0,0],odd:[0,0,0,0,0,0,0]},endpoints={};
  for(const N of ns){
    const geom=makeGeom(2,[2,4,3],[2,2,2],N+1),P=characteristic(geom),G=N%2?1n:4n;
    const j=diskCount(P,G,8100n);need(j<5,"historical fixed-shape exclusion");
    counts[N%2?"odd":"even"][j]++;
    if(N===38||N===79)endpoints[N]=decimal(margin(2,[2,4,3],[2,2,2],N,0n).price,13);
  }
  need(counts.even.join()==="5,5,0,9,0,0,0"&&counts.odd.join()==="11,10,0,19,0,0,0","old 59-point root census");
  const h=makeGeom(63,[64,128,96],[63,63,63],80),I=padd([0n,...h.D],pscale(W,-h.h));
  const q=NODES.map(a=>padd(I,pscale(h.D,-a)));
  const F=NODES.flatMap((_,j)=>parts.map(f=>pmul(pmul(q[(j+1)%3],q[(j+2)%3]),f)));
  const projection_det=String(detExact(F));
  need(projection_det==="-33893138968702360622778957018897038966784","archived projection determinant");
  return {counts,endpoints,projection_det};
}


function finiteGrid(){
  const all=gridShapes(),ns=[...new Set([40,81,...Array.from({length:39},(_,i)=>i+1),...Array.from({length:40},(_,i)=>2*i+1)])].sort((a,b)=>a-b);
  const best=new Map(),secondWinner=new Map(),mins=new Map();let entries=0;
  for(const {K,E,G,key} of all){
    const g=periodicMass(K,E,G).mass;
    for(const N of ns){
      constraintRank(K,E,G,N);
      const r=subI(margin(K,E,G,N,0n).price,g),old=best.get(N);
      mins.set(N,mins.has(N)&&mins.get(N)<r[0]?mins.get(N):r[0]);
      if(!old||r[1]<old.r[1]){
        if(old&&(!secondWinner.has(N)||old.r[0]<secondWinner.get(N)))secondWinner.set(N,old.r[0]);
        best.set(N,{key,r});
      }else if(!secondWinner.has(N)||r[0]<secondWinner.get(N))secondWinner.set(N,r[0]);
      entries++;
    }
  }
  const rows=ns.map(N=>{
    const b=best.get(N),price=[mins.get(N),b.r[1]];
    const success=price[1]<0n;need(success||(price[0]>0n),"ambiguous sign");
    need(success===(N===40||N===79||N===81),"signed stopping census");
    return {N,shape:b.key,minimum:decimal(price,13),separated:secondWinner.get(N)>b.r[1]};
  });
  need(entries===6832&&all.length===112&&rows.length===61,"grid cardinality");
  return {shapes:all.length,entries,rows};
}


function formalControls(){
  // Exact Gaussian weights after multiplying by 2^j, and (17) on each even monomial.
  const oddDouble=n=>{let s=1n;for(let j=1;j<=n;j++)s*=BigInt(2*j-1);return s};
  const fac=n=>{let s=1n;for(let j=2;j<=n;j++)s*=BigInt(j);return s};
  let n=0;for(let a=0;a<=8;a++)for(let b=0;b<=10;b++){
    const mult=Array.from({length:b},(_,j)=>BigInt(2*a+1+2*j)).reduce((s,t)=>s*t,1n);
    need(oddDouble(a+b)===oddDouble(a)*mult,"order-shift coefficient on monomial");
    need(oddDouble(a+1)===BigInt(2*a+1)*oddDouble(a),"Gaussian weighted derivative");
    need(fac(b)>0n,"exponential coefficient");n++;
  }return n;
}
function divided(p,h){let b=1n;return p.slice(h).map((x,i)=>{if(i)b=b*BigInt(h+i)/BigInt(i);return b*x})}
function factors(a){
  let p=[1n];for(let j=0;j<3;j++){
    const d=a[j],root=NODES[j];let bin=1n;
    const v=Array.from({length:d+1},(_,i)=>{if(i)bin=bin*BigInt(d+1-i)/BigInt(i);
      return bin*(-root)**BigInt(d-i)});
    p=pmul(p,v);
  }return p
}
function arithmeticData(K,E,G,m){
  const n=K*m,h=G.reduce((a,b)=>a+b)-K,H=h*m+3,d=E.reduce((a,b)=>a+b)*m+11,sigma=d-H;
  let D=1n,C=1n,paid=[];
  for(const p of sieve(Math.max(sigma,H))){
    let b=0,q=p;while(q<=d){b++;q*=p}
    D*=BigInt(p)**BigInt(p<=H?2*b:1);
    if(p>H||p*p<=d)continue;
    const inner=[0,1,2].every(i=>E.reduce((s,k,j)=>s+(k*m+4-Number(j===i))%p,0)<H%p);
    const outer=[0,1,2].every(i=>G.reduce((s,k,j)=>s+(k*m+1-Number(j===i))%p,0)<n%p-1);
    if(inner||outer){C*=BigInt(p);paid.push(p)}
  }
  need(D%C===0n,"integer price");return {D,C,paid,H,n,d}
}
function physicalRows(K,E,G,m){
  const ar=arithmeticData(K,E,G,m),{n,H,d}=ar;
  const q=[],T=d+n;let ell=1n;for(let i=1n;i<=BigInt(T);i++)ell=ell/gcd(ell,i)*i;
  const A=[0n],B=[0n];
  for(let i=1;i<=T;i++){A.push(ell/BigInt(i));B.push(i%2?2n*A[i]:0n)}
  const abser=pmul(A,B).slice(0,T+1),f=[A.map(t=>ell*t),B.map(t=>ell*t),abser];
  const inner=[0,1,2].map(i=>divided(factors(E.map((e,j)=>e*m+4-Number(j===i))),H));
  for(let j=0;j<3;j++){
    const u=factors(G.map((e,i)=>e*m+1-Number(i===j)));
    for(const v of inner){
      const r=divided(pmul(u,v),n);need(r.length===d,"physical degree");
      for(const ff of f)for(let b=1;b<=n;b++)need(r.reduce((a,x,i)=>a+x*ff[i+b],0n)===0n,"moment contact");
      q.push(r);
    }
  }
  function at(N){
    const z=BigInt(N+1),gp=f.map(ff=>{let w=0n;return ff.slice(0,d).map(t=>w=w*z+t)});
    const height=G[1]+G[2]-Math.max(0,G.reduce((a,b)=>a+b)-K-E[1])-K;
    const den=ar.C*ell**2n*(N%2?1n:2n**BigInt(height*m));
    const rows=q.map(pol=>[ell**2n*pol.reduceRight((v,x)=>v*z+x,0n),...gp.map(g=>pol.reduce((a,x,i)=>a+x*g[i],0n))]);
    const cleared=rows.map(r=>r.map(x=>{const v=x*ar.D;need(v%den===0n,"nonintegral paid value");return v/den}));
    return cleared
  }
  return {at,ar};
}

function simultaneousPayment(){
  const s=physicalRows(95,[96,192,144],[95,95,95],1),rows=s.at(38),p=65537n;
  need(s.ar.paid.includes(97)&&rows.flat().length===36,"even combined control");
  const den=2n**95n*s.ar.C,v=gcd(s.ar.D,den);
  return {m:1,N:38,outer:95,odd_primes:s.ar.paid,odd_product:String(s.ar.C),dyadic:"2^95",
    clearing_numerator:String(s.ar.D/v),clearing_denominator:String(den/v),entries:36,
    first_row_mod_65537:rows[0].map(t=>String((t%p+p)%p))};
}
function earlyControls(){
  const c=periodControls(),digit=shiftedDigitControl();
  need(38n**432n>2n**1500n,"false product violates prior root bound");
  const sextic=characteristic(makeGeom(2,[2,4,3],[2,2,2],41));
  need(sextic.join(",")==="1043677052928,-34861779183992832,282100046396440887296,-2073749860986639415638016,5496866835163149754058200000,-6159153350465933957369843750000,213623046875","known sextic");
  return {...c,digit,even_payment:simultaneousPayment(),formal_monomials:formalControls(),rational_replacement:"constant column loses rank; with old column it violates prior"};
}
function historicalWall(){
  // Fourth power of the off-face witness, using e > 19/7, at alpha = 9/4.
  const numerator=19n**19n*(128n*(128n**2n-1n))**4n*3n**5n*2n**9n;
  const denominator=7n**19n*416n**4n*2n**14n*2n**5n*257n**9n;
  need(16n*numerator>81n*denominator,"negative-side witness exceeds 3/2");
  return {alpha_endpoint:"9/4",paid_lower:"3/2",fourth_power_lower:frac(numerator,denominator).map(String)};
}
function betaProof(period){
  const M=32,R=48,k=95n;
  let beta=[[0n,1n],frac(1n,BigInt(M))];
  for(let r=1;r<=R;r++)beta.push(frac(beta[r][0]*BigInt(r),beta[r][1]*BigInt(M+r)));
  const mul=(a,b)=>frac(a[0]*b[0],a[1]*b[1]);
  const weight=(prev,x,r)=>frac(prev[0]*(BigInt(r)*x[1]-x[0]),prev[1]*BigInt(r+1)*x[1]);
  let center=period.firstMass;
  for(const [a,b] of period.pieces){
    let value=frac(0n);
    for(let j=1;j<M;j++)value=plusF(value,rationalDifference(inverseAt(a,j),inverseAt(b,j)));
    let A=a,B=b;
    for(let r=1;r<=R;r++){
      value=plusF(value,mul(rationalDifference(B,A),beta[r]));
      A=weight(A,a,r);B=weight(B,b,r);
    }
    center=plusF(center,frac(value[0],value[1]*k));
  }
  const err=mul(frac(2n*BigInt(period.pieces.length),k),beta[R+1]);
  const lo=rationalDifference(center,err),hi=plusF(center,err);
  const br=[rat(...lo)[0],rat(...hi)[1]];
  need(br[0]<=period.mass[1]&&br[1]>=period.mass[0],"independent exact beta and Euler bounds disagree");
  return {periods_summed:M,series_terms:R,center: center.map(String),radius:err.map(String),enclosure:decimal(br,20)};
}
function fullCertificate(saved){
  const controls=earlyControls();
  const rank=exactRankData(),continuation=uniformDiscs(),spectral=spectralCertificate(saved?.spectral);
  const exact_prime_mass=betaProof(periodicMass(95,[96,192,144],[95,95,95]));
  return {version:2,controls,rank,continuation,spectral,exact_prime_mass,physical:physicalTransition95(),old:oldStopping(),historical_off_face:historicalWall(),grid:finiteGrid()};
}

function oneShape(values){
  const [N,K,...weights]=values.map(Number);
  need(values.length===8&&[N,K,...weights].every(v=>Number.isSafeInteger(v)&&v>0),"use N k G0 G1 G2 E0 E1 E2, positive integers");
  need(Number.isSafeInteger(N+1)&&Number.isSafeInteger(weights.reduce((a,b)=>a+b,0)+2*K),"input integer precision");
  const G=weights.slice(0,3),E=weights.slice(3),h=G.reduce((a,b)=>a+b)-K,total=E.reduce((a,b)=>a+b);
  need(G.every(v=>v>=K)&&E.every((e,j)=>e>=h-G[j]+(j===1?K:0))&&2*h<=total&&total<=3*h,"admissibility inequalities");
  const d2=G[1]+G[2]-Math.max(0,h-E[1])-K,m=periodicMass(K,E,G),dy=N%2?rat(0n):multI(rat(BigInt(d2),BigInt(K)),LOG2);
  const cost=subI(subI(rat(BigInt(total),BigInt(K)),dy),m.mass);
  const result={N,K,G,E,h,dyadic:decimal(dy,15),periodic_gain:decimal(m.mass,15),arithmetic_cost:decimal(cost,15)};
  try{
    const d=spectrum(K,E,G,N);result.point=d.C.P.map(String);result.slow=decimal(d.slow,15);
    result.price=decimal(addI(cost,d.slow),15);result.centers=d.roots.map(q=>q.map(String))
  }catch(error){result.spectral_check=error.message}
  return result;
}
const flag=process.argv[2]||"--verify";
if(flag==="--controls"){
  console.log(JSON.stringify(earlyControls(),null,2))
}else if(flag==="--make"){
  console.log(JSON.stringify(fullCertificate(),null,2))
}else if(flag==="--verify"){
  const supplied=JSON.parse(readFileSync(new URL("block2_certificate.json",import.meta.url),"utf8"));
  const computed=fullCertificate(supplied);
  need(JSON.stringify(supplied)===JSON.stringify(computed),"saved full certificate mismatch");
  console.log("FINITE CHECKS PASSED. 82 periodic pieces, 7 phase root disks, Schur 4/6/6, 1002 physical units, 6832 grid entries and 6 uniform disks for z >= 39.");
  const shape=makeGeom(95,[96,192,144],[95,95,95],80),rep={};
  const chi=characteristic(shape,rep);need(chi.map(String).join()===supplied.spectral.at[79].septic.coefficients.join(),"supplied phase septic");
  console.log(describeTie(95,checkActualTransfer(95,[96,192,144],shape,rep,chi)));
  for(const n of [38,40,77,79])console.log(n,computed.spectral.at[n].limiting_test);
}else if(flag==="--shape"){
  console.log(JSON.stringify(oneShape(process.argv.slice(3)),null,2));
}else throw Error("use --verify, --make, --controls or --shape");
