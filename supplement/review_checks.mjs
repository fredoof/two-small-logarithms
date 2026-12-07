import {neighborReplay} from "./neighbor_replay.mjs";
import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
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
function polynomialDiscBounds(p,t,r){
  const a=shifted(p,t),den=S**BigInt(p.length-1),c=isqrt(a[0][0]**2n+a[0][1]**2n);
  let v=0n;for(let j=a.length-1;j>0;j--)v=ce(v+norm1(a[j]),r);
  return [fl((c-v)*S,den),ce((c+1n+v)*S,den)];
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
function neighborDiscs(){
  const C=makeGeom(95,[96,192,144],[95,95,96],78);
  const pairs=C.B.map((_,i)=>pmul(C.B[(i+1)%3],C.B[(i+2)%3]));
  const H=pairs.reduce((a,p,i)=>padd(a,pscale(p,C.g[i])),[]);
  const G=deflate(padd(pmul(W,H),pscale([0n,...C.ss],-1n)),0n),F=padd(pscale(deflate(C.ss,0n),78n),G);
  const I=padd([0n,...C.D],pscale(W,-C.h));
  const points=[[505,205],[505,-205],[-98,0],[-696,190],[-696,-190]];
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
  // The sum of all six roots is (L*z+B)/den. Five roots are in the displayed disks.
  const zero=makeGeom(95,[96,192,144],[95,95,96],0).P;
  const one=makeGeom(95,[96,192,144],[95,95,96],1).P;
  const L=zero[5]-one[5],B=-zero[5],den=zero[6];need(den>0n&&one[6]===den,"Vieta");
  const reMax=cells.reduce((total,c)=>total+BigInt(c.center[0])+ce(S,BigInt(c.inverse_radius)),0n);
  const reMin=cells.reduce((total,c)=>total+BigInt(c.center[0])-ce(S,BigInt(c.inverse_radius)),0n);
  need(L>2n*den&&((L-2n*den)*39n+B)*S>den*reMax,"large root >2z");
  need(L<4n*den&&((4n*den-L)*39n-B)*S> -den*reMin,"large root <4z");
  return {variable:"1/z in [0,1/39]",cells,vieta:[L,B,den].map(String)};
}



function neighborConstraintMinor(){
 const g=[96n,96n,97n],s=[100n,196n,148n],eta=-195n,e=-96n,t=-1n,d=t*(t+sum(s)),ell=[s[0]+eta,s[1],s[2]];
 function M(j,v){return v.map((x,i)=>g[j]*x+(i===j?sum(s.map((b,l)=>b*v[l]))+eta*v[j]:0n))}
 function at(z){
   const cols=NODES.map((_,c)=>{
     const v=NODES.map((_,i)=>BigInt(i===c)),u=M(0,v),rhs=u.map(x=>-z*x),sr=sum(s.map((x,i)=>x*rhs[i])),J=rhs.map(x=>sr-(t+sum(s))*x);
     const B=u.map(x=>d*z*z*x),T=u.map((x,j)=>-x-e*v[j]);
     for(let j=0;j<3;j++){const w=M(j,J),b=M(j,v);for(let i=0;i<3;i++){
       B[i]+=(NODES[j]-z)*w[i];if(j)T[i]-=z*b[i]/NODES[j];
     }}
     return [B[0]-B[1],B[0]-B[2],sum(ell.map((x,i)=>x*T[i]))];
   });return detExact(cols)
 }
 let v=Array.from({length:6},(_,i)=>at(BigInt(39+i))),ds=[];
 while(v.length){ds.push(v[0]);v=v.slice(1).map((x,i)=>x-v[i])}
 need(ds[0]!==0n&&ds.every(x=>x*ds[0]>=0n),"six-mode constraint minor");
 return ds.map(String);
}

function mixedCells(K,E,G){
  const k=BigInt(K), es=E.map(BigInt),gs=G.map(BigInt),h=sum(gs)-k;
  const breaks=new Map();
  for(const w of new Set([...es,...gs,k,h]))for(let j=0n;j<=w;j++){
    const point=frac(j,w);breaks.set(point.join("/"),point);
  }
  const ends=[...breaks.values()].sort(cmp),old=[],extra=[],all=[],clipped=[],full=[];
  for(let i=1;i<ends.length;i++){
    const a=ends[i-1],b=ends[i],mid=plusF(a,b),floor=w=>w*mid[0]/(2n*mid[1]);
    const cuts=new Map([[a.join("/"),a],[b.join("/"),b]]);
    function split(c,d){
      if(c===0n)return;
      const u=c>0n?frac(-d,c):frac(d,-c);
      if(cmp(a,u)<0&&cmp(u,b)<0)cuts.set(u.join("/"),u);
    }
    const B=sum(es)-h,b0=floor(h)-sum(es.map(floor)),A=sum(gs),a0=-sum(gs.map(floor));
    split(B,b0);split(B,b0-1n);split(A-k,a0+floor(k));split(sum(es),-sum(es.map(floor))-1n);
    for(let j=0;j<3;j++)split(gs[j]+es[j]-h,-floor(gs[j])-floor(es[j])+floor(h)-1n);
    for(let f=0;f<=3;f++)split(A+B-k,a0+b0+floor(k)-BigInt(f));
    const c=[...cuts.values()].sort(cmp);
    for(let j=1;j<c.length;j++){
      const left=c[j-1],right=c[j],m=plusF(left,right),D=2n*m[1],res=w=>w*m[0]%D;
      const s=sum(es.map(res))-res(h),a=sum(gs.map(res)),r=res(k);
      const wraps=gs.filter((g,l)=>res(g)+res(es[l])-res(h)>=D).length;
      const oldPass=s<0n||a<r;
      const joint=s>=0n&&s<D&&a+s-BigInt(wraps)*D<r;
      if(oldPass)old.push([left,right]);else if(joint)extra.push([left,right]);
      if(oldPass||joint)all.push([left,right]);
      const clipJoint=s>=0n&&s<D&&a+D-res(h)-BigInt(wraps)*D<=r;
      if(!oldPass&&!joint&&clipJoint)clipped.push([left,right]);if(oldPass||joint||clipJoint)full.push([left,right]);
    }
  }
  return {all,old,extra,h,clipped,full};
}
function mixedMass(K,h,intervals,periods=128){
  const k=BigInt(K);let first=frac(0n),later=rat(0n);
  for(const [a,b] of intervals){
    const c=greater(a,frac(1n,h));
    if(cmp(c,b)<0)first=plusF(first,rationalDifference(invF(c),invF(b)));
    for(let i=1;i<periods;i++){
      const lo=inverseAt(a,i),hi=inverseAt(b,i);
      later=addI(later,rat(lo[0]*hi[1]-hi[0]*lo[1],lo[1]*hi[1]));
    }
    later=addI(later,tailEnclosure(a,b,periods));
  }
  return addI(rat(first[0],k*first[1]),multI(rat(1n,k),later));
}
function finiteMass(K,h,intervals,X){
  const cap=frac(BigInt(X),BigInt(K));let mass=frac(0n);
  for(let j=0;BigInt(j)*BigInt(K)<BigInt(X);j++)for(const [a,b] of intervals){
    const l=greater(shiftFraction(a,j),frac(1n,h)),r=less(shiftFraction(b,j),cap);
    if(cmp(l,r)<0)mass=plusF(mass,rationalDifference(invF(l),invF(r)));
  }
  return frac(mass[0],mass[1]*BigInt(K));
}
function mixedPrice(K,E,G,points,keepCells=false){
  const c=mixedCells(K,E,G),s=mixedMass(K,c.h,c.all),old=mixedMass(K,c.h,c.old),more=mixedMass(K,c.h,c.extra);
  const clip=mixedMass(K,c.h,c.clipped),total=mixedMass(K,c.h,c.full);
  const independent=periodicMass(K,E,G).mass;
  need(independent[0]<=old[1]&&old[0]<=independent[1],"independent old prime mass");
  const both=addI(old,more);need(both[0]<=s[1]&&s[0]<=both[1],"disjoint prime mass");
  const clipped=finiteMass(K,c.h,c.all,64),prices={};
  for(const N of points){
    const q=margin(K,E,G,N,0n);
    prices[N]={before_bands:decimal(q.price,12),old:decimal(subI(q.price,old),12),all:decimal(subI(q.price,s),12),
      cutoff64:decimal(subI(q.price,rat(...clipped)),12),with_degree_clip:decimal(subI(q.price,total),12),principal:decimal(q.principal,12),slow:decimal(q.slow,12)};
  }
  const out={K,E,G,h:String(c.h),old:decimal(old,12),extra:decimal(more,12),total:decimal(s,12),extra_cells:c.extra.length,degree_clip_extra:decimal(clip,12),with_degree_clip:decimal(total,12),clip_cells:c.clipped.length,
    old_mass_through64:finiteMass(K,c.h,c.old,64).map(String),extra_mass_through64:finiteMass(K,c.h,c.extra,64).map(String),prices};
  if(keepCells)out.intervals=Object.fromEntries(["old","extra","clipped"].map(which=>[which,c[which].map(iv=>iv.map(p=>p.join("/")))]));
  return out;
}
function finiteMixedControl(){
  const p=53,K=95,E=[96,192,144],G=[95,95,96],m=5,n=K*m,H=191*m+3;
  function poly(e){
    let x=[1];
    for(let i=0;i<3;i++)for(let j=0;j<e[i];j++){
      const y=Array(x.length+1).fill(0),a=Number(NODES[i]);
      for(let r=0;r<x.length;r++){y[r]=(y[r]-a*x[r]+p)%p;y[r+1]=x[r]}
      x=y;
    }return x;
  }
  function derivative(a,d){
    let c=1n;return a.slice(d).map((v,i)=>{if(i)c=c*BigInt(d+i)/BigInt(i);return Number(BigInt(v)*c%53n)});
  }
  const inner=NODES.map((_,i)=>derivative(poly(E.map((e,j)=>e*m+4-Number(j===i))),H));
  const inn=inner.map(v=>v.filter(Boolean).length),out=[];
  for(let j=0;j<3;j++){
    const u=poly(G.map((g,l)=>g*m+1-Number(l===j)));
    for(const v of inner){
      const q=Array(u.length+v.length-1).fill(0);
      for(let a=0;a<u.length;a++)if(u[a])for(let b=0;b<v.length;b++)q[a+b]+=u[a]*v[b];
      out.push(derivative(q.map(t=>{need(Number.isSafeInteger(t),"mod-53 exact product");return t%53}),n).filter(Boolean).length);
    }
  }
  const jj=[];
  for(let i=0;i<3;i++)for(let j=0;j<3;j++){
    const a=G.map((v,l)=>(v*m+1-Number(j===l))%p),b=E.map((v,l)=>(v*m+4-Number(i===l))%p),t=H%p,r=n%p;
    const s=b.reduce((c,w)=>c+w,0)-t,A=a.reduce((c,w)=>c+w,0),F=a.filter((v,l)=>v+Math.max(0,b[l]-t)>=p).length;
    need(s>=0&&s<p&&A>=r-1&&A+s-p*F<r,"finite test passes only with mixed rule");jj.push(A+s-p*F);
  }
  need(inn.join()==="966,882,903"&&out.every(x=>x===0),"inner nonzero and outer zero");
  return {m,p,n,H,inner_nonzero:inn,outer_nonzero:out,shifted_low_degrees:jj};
}
function allCharts(K,E,G){
 const k=BigInt(K),e=E.map(BigInt),g=G.map(BigInt),h=sum(g)-k,charts=[{e,g,recip:false}];
 for(let i=0;i<3;i++)charts.push({e:e.map((v,j)=>j===i?h-sum(e):v),g:g.map((v,j)=>j===i?0n:v),recip:true});
 const map=new Map();for(const x of charts){
   for(const w of new Set([...x.e,...x.g,k,h].map(ab))){if(!w)continue;for(let j=0n;j<=w;j++){const p=frac(j,w);map.set(p.join("/"),p)}}
 }
 const edges=[...map.values()].sort(cmp),all=[],plus=[];
 for(let i=1;i<edges.length;i++){
  const a=edges[i-1],b=edges[i],m=plusF(a,b),flo=w=>fl(w*m[0],2n*m[1]),cuts=new Map([[a.join("/"),a],[b.join("/"),b]]);
  function cut(w,c){if(!w)return;let p=w>0n?frac(-c,w):frac(c,-w);if(cmp(a,p)<0&&cmp(p,b)<0)cuts.set(p.join("/"),p)}
  for(const x of charts){
   const B=sum(x.e)-h,b0=flo(h)-sum(x.e.map(flo)),A=sum(x.g),a0=-sum(x.g.map(flo));
   cut(B,b0);cut(B,b0-1n);cut(sum(x.e),-sum(x.e.map(flo))-1n);if(!x.recip)cut(A-k,a0+flo(k));
   for(let j=0;j<3;j++)cut(x.g[j]+x.e[j]-h,-flo(x.g[j])-flo(x.e[j])+flo(h)-1n);
   for(let j=0;j<=3;j++){cut(A+B-k,a0+b0+flo(k)-BigInt(j));cut(A-h-k,a0+1n+flo(h)+flo(k)-BigInt(j))}
  }
  const ends=[...cuts.values()].sort(cmp);
  for(let j=1;j<ends.length;j++){
   const l=ends[j-1],r=ends[j],v=plusF(l,r),D=2n*v[1],res=w=>w*v[0]-D*fl(w*v[0],D);
   let direct=false,any=false;
   for(const x of charts){const t=res(h),rr=res(k),s=sum(x.e.map(res))-t,A=sum(x.g.map(res)),F=BigInt(x.g.filter((a,i)=>res(a)+res(x.e[i])-t>=D).length);
     const simple=A+s-F*D,clipped=A+D-t-F*D;
     const ok=s<0n||(!x.recip&&A<rr)||(s>=0n&&s<D&&(simple<rr||(x.recip&&simple===rr)||clipped<=rr));
     if(!x.recip)direct=ok;any=any||ok;
   }
   if(any)all.push([l,r]);if(any&&!direct)plus.push([l,r]);
  }
 }
 // Merge adjacent intervals only after selecting the chart in each separate open cell.
 function merge(list){const out=[];for(const iv of list){if(out.length&&cmp(out.at(-1)[1],iv[0])===0)out.at(-1)[1]=iv[1];else out.push(iv.slice())}return out}
 return {all:merge(all),plus:merge(plus),h};
}

function completeGrid(){
  const Ns=[...new Set([40,81,...Array.from({length:39},(_,i)=>i+1),...Array.from({length:40},(_,i)=>2*i+1)])].sort((a,b)=>a-b);
  const shapes=gridShapes(),rows=[],keys=[];
  for(const {K,E,G,key} of shapes){
    const mass=periodicMass(K,E,G).mass,row=[];keys.push(key);
    for(const N of Ns){
      constraintRank(K,E,G,N);
      const x=subI(margin(K,E,G,N,0n).price,mass),l=fl(x[0]*1000000000n,S),r=ce(x[1]*1000000000n,S);
      need(l+1n===r&&(l>0n||r<0n),"strict interval with width one tick");
      row.push(l);
    }rows.push(row);
  }return {Ns,rows,keys};
}
function decodeGrid(cert){
  need(cert.scale===1000000000&&cert.shapes.length===112&&cert.indices.length===61,"grid axes");
  const bytes=Buffer.from(cert.payload_b64,"base64"),parity=[[],[]];let offset=0;
  cert.indices.forEach((n,i)=>parity[n%2].push(i));
  function read(){
    let q=0n,shift=0n;
    for(;;){need(offset<bytes.length&&shift<64n,"grid varint");const v=bytes[offset++];q|=BigInt(v&127)<<shift;if(v<128)return q&1n?-(q+1n)/2n:q/2n;shift+=7n}
  }
  let prev=Array(61).fill(0n),rows=[];
  for(let i=0;i<112;i++){
    const row=Array(61);for(const idx of parity){let slope=0n,value=0n;for(const j of idx){slope+=read();value+=slope;row[j]=prev[j]+value}}
    rows.push(row);prev=row;
  }
  need(offset===bytes.length,"trailing grid data");
  const expanded=["shape\\N\t"+cert.indices.join("\t"),...rows.map((r,i)=>[cert.shapes[i],...r].join("\t"))].join("\n")+"\n";
  need(createHash("sha256").update(expanded,"utf8").digest("hex")===cert.expanded_tsv_sha256,"expanded grid SHA-256");
  return {rows,expanded};
}
function verifyGrid(cert,prior){
  const {rows}=decodeGrid(cert),c=completeGrid();need(c.Ns.join()===cert.indices.join()&&c.keys.join()===cert.shapes.join(),"shape names and integer N");
  for(let i=0;i<rows.length;i++)need(rows[i].every((x,j)=>x===c.rows[i][j]),"individual interval at "+cert.shapes[i]);
  for(let j=0;j<c.Ns.length;j++){
    const w=rows.reduce((x,r)=>x<r[j]?x:r[j],rows[0][j]),record=prior.grid.rows[j];
    need(record.N===c.Ns[j],"fine minimum index");
    const z=record.minimum.slice(1,-1).split(",").map(s=>BigInt(s.replace(".","")));
    need(w*10000n<=z[0]&&z[1]<=(w+1n)*10000n,"fine minimum outside stored grid interval");
    need((w+1n<0n)===[40,79,81].includes(c.Ns[j]),"unexpected sign of finite-grid minimum");
  }return rows.length*c.Ns.length;
}
function targetSurvey(){
  const map=new Map(gridShapes().map(v=>[v.key,v]));
  function add(K,G,E){const key=[K,...G,...E].join(":");map.set(key,{K,G,E,key})}
  add(95,[95,95,96],[96,192,144]);add(95,[95,95,96],[96,192,128]);
  add(675,[676,676,676],[687,1374,916]);add(50,[50,50,51],[51,102,77]);add(75,[75,75,76],[76,152,114]);
  const out=[];
  for(const {K,G,E,key} of map.values()){
    const v=mixedCells(K,E,G),mass=mixedMass(K,v.h,v.full),q=margin(K,E,G,1,0n),paid=subI(q.price,mass);
    constraintRank(K,E,G,1);
    const charts=allCharts(K,E,G),re=mixedMass(K,v.h,charts.plus),combined=subI(paid,re);
   out.push({key,price:combined,direct:paid,extra:addI(mixedMass(K,v.h,v.extra),mixedMass(K,v.h,v.clipped)),reciprocal:re});
  }
  out.sort((a,b)=>a.price[1]<b.price[1]?-1:a.price[1]>b.price[1]?1:0);
  const lo=out.reduce((v,r)=>v<r.price[0]?v:r.price[0],out[0].price[0]);
  return {count:out.length,minimum:decimal([lo,out[0].price[1]],12),
   ranking:out.map(v=>({key:v.key,cost:decimal(v.price,12),extra:decimal(v.extra,12),direct:decimal(v.direct,12),reciprocal:decimal(v.reciprocal,12)}))};
}

function neighborData(){
 const K=95,E=[96,192,144],G=[95,95,96],ns=[1,32,34,36,38,40,75,77,79];
 const c=mixedPrice(K,E,G,ns,true),orig=mixedPrice(K,E,[95,95,95],[1,38,79]);
 const control=mixedPrice(50,[51,102,77],[50,50,51],[38]);
 need(orig.extra_cells===0&&orig.clip_cells===0,"original equal-outer obstruction");
 need(control.prices[38].cutoff64==="[-0.004464515493,-0.004464515492]","b4 cutoff control");
 need(c.extra_cells===32&&c.prices[38].all==="[-0.003006554969,-0.003006554968]"&&c.prices[38].with_degree_clip==="[-0.004318139162,-0.004318139161]","neighbor paid endpoints");
 need(c.prices[79].all==="[-0.008811471589,-0.008811471588]","neighbor odd endpoint");
 const shapes=allCharts(K,E,G);need(shapes.plus.length===0,"reciprocal chart diagnostic");
 const allGamma=mixedMass(K,shapes.h,shapes.all);
 const grid=[];for(let N=1;N<=79;N++){
   if(!(N%2)&&N>40)continue;
   const p=subI(margin(K,E,G,N,0n).price,allGamma);
   need((p[1]<0n)===(N===38||N===40||N===79)&&!(p[0]<=0n&&p[1]>=0n),"neighbor finite census");
   grid.push([N,decimal(p,12)]);
 }
 const priors={};for(const n of [38,79]){const v=spectrum(K,E,G,n);priors[n]={point:v.C.P.map(String),centers:v.roots.map(a=>a.map(String)),logs:v.roots.map(p=>decimal(perRoot(v.C,p),12)),prior:decimal(v.prior,12)}}
 const tar=targetSurvey();
 return {shape:c,original:orig,positive_control:control,mod53:finiteMixedControl(),uniform:neighborDiscs(),rank_minor:neighborConstraintMinor(),
 endpoint_roots:priors,neighbor_census:grid,target:{number_tested:tar.count,minimum:tar.minimum,best_eight:tar.ranking.slice(0,8),chart_improvements:tar.ranking.filter(row=>row.reciprocal!=="[0.000000000000,0.000000000000]").length}};
}

function targetTable(t){
 return ["k:G0:G1:G2:E0:E1:E2\tfull price\tnew direct saving\tprice before reciprocal charts\tadditional chart saving",
 ...t.ranking.map(v=>[v.key,v.cost,v.extra,v.direct,v.reciprocal].join("\t"))].join("\n")+"\n";
}
const mode=process.argv[2]||"--verify";
const read=name=>readFileSync(new URL(name,import.meta.url),"utf8");
const grid=JSON.parse(read("grid_6832.json"));
if(mode==="--table"){console.log(decodeGrid(grid).expanded.trimEnd())}
else if(mode==="--verify"){
 const prior=JSON.parse(read("block2_certificate.json"));
 need(verifyGrid(grid,prior)===6832,"stored complete grid");
 need(JSON.stringify(neighborData())===JSON.stringify(JSON.parse(read("mixed_neighbor.json"))),"neighbor facts");
 need(targetTable(targetSurvey())===read("target_117.tsv").replace(/\r\n/g,"\n"),"117 target prices");
 need(JSON.stringify(neighborReplay(makeGeom))===JSON.stringify(JSON.parse(read("neighbor_transfer.json"))),"physical and transfer-to-phase ties at both neighboring endpoints");
 console.log("FINITE CHECKS PASSED. 6832 stored individual intervals and 61 fine minima; 6 neighboring branches; 2 defining-row transitions of 1004 units, 6 finite transfer/phase comparisons; 60 census points and 117 target prices; mixed prime 53.");
}else throw Error("use --verify or --table");
