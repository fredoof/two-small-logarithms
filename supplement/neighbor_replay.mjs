import {createHash as endpointHash} from "node:crypto";
import {checkedUnitStep,comparePhysicalUnit} from "./transfer_tie.mjs";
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
const W=[0n,-1n,0n,1n], NODES=[0n,1n,-1n],parts=[[-1n,0n,1n],[0n,1n,1n],[0n,-1n,1n]];
function padd(a,b){return Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]??0n)+(b[i]??0n))}
function pscale(a,x){return a.map(t=>t*x)}
function pmul(a,b){let r=Array(a.length+b.length-1).fill(0n);a.forEach((x,i)=>b.forEach((y,j)=>r[i+j]+=x*y));return r}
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


const nd=[0n,1n,-1n];
const ident=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>BigInt(i===j)));

function sixConstraints(w,z){
  const s=w.slice(0,3),g=w.slice(3,6),eta=w[6],e=w[7],t=1n+g[0]+g[1]+g[2]+eta+e,ss=s[0]+s[1]+s[2],d=t*(t+ss),x=nd.map(a=>a-z);
  function M(j,v){const a=v.map(t=>g[j]*t);a[j]+=s[0]*v[0]+s[1]*v[1]+s[2]*v[2]+eta*v[j];return a}
  const rows=[[],[],[]];
  for(let col=0;col<9;col++){
    const j=Math.floor(col/3),v=nd.map((_,i)=>BigInt(i===col%3)),u=M(j,v),r=u.map(b=>x[j]*b),sr=s[0]*r[0]+s[1]*r[1]+s[2]*r[2],J=r.map(b=>sr-(t+ss)*b);
    const b=u.map(c=>d*x[j]*x[j]*c);
    for(let i=0;i<3;i++){const w=M(i,J);for(let h=0;h<3;h++)b[h]+=x[i]*w[h]}
    rows[0].push(b[0]-b[1]);rows[1].push(b[0]-b[2]);
    const third=u.map(x=>-x);
    if(j===0){
      for(let h=0;h<3;h++)third[h]-=e*v[h];
      for(let i=1;i<3;i++){const val=M(i,v);for(let h=0;h<3;h++)third[h]-=z*val[h]/nd[i]}
    }else{for(let h=0;h<3;h++)third[h]+=z*u[h]/nd[j]}
    rows[2].push((s[0]+eta)*third[0]+s[1]*third[1]+s[2]*third[2]);
  }return rows;
}
function sixWeights(m){return [96n*m+4n,192n*m+4n,144n*m+4n,95n*m+1n,95n*m+1n,96n*m+1n,-191n*m-4n,-95n*m-1n]}
const sixPath=[[7,-95],[0,96],[1,192],[2,144],[3,95],[6,-191],[4,95],[5,96]];
function sixTransfer(m,z){
  const w=sixWeights(m),L=sixConstraints(w,z),H=L.map(r=>r.slice(0,3)),piv=detExact(H);
  need(piv!==0n,"six-mode chart singular");
  let den=piv,Y=Array.from({length:9},(_,i)=>Array.from({length:6},(_,l)=>{
    if(i>=3)return BigInt(i===l+3)*piv;
    return detExact(H.map((r,j)=>r.map((v,c)=>i===c?-L[j][l+3]:v)));
  }));
  const annihilates=(M,X)=>timesMatrix(M,X).flat().every(v=>v===0n);
  need(annihilates(L,Y),"exact initial constraints");
  for(const [c,sl] of sixPath)for(let j=0;j<Math.abs(sl);j++){
    let [A,d]=checkedUnitStep(w,c,Math.sign(sl),Y,z);
    let h=ab(d);for(const row of A){if(h===1n)break;for(const v of row){h=gcd(h,v%h);if(h===1n)break}}
    if(d<0n)h=-h;if(h!==1n)for(const row of A)for(let i=0;i<6;i++)row[i]/=h;
    den*=d/h;Y=A;
  }
  need(w.join()===sixWeights(m+1n).join()&&annihilates(sixConstraints(w,z),Y),"exact 18 next-order constraints");
  if(den<0n){den=-den;Y=Y.map(r=>r.map(v=>-v))}return [Y.slice(3),den];
}
function sixRepresentation(C){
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
  need(C.g[0]===C.k&&C.g[1]===C.k&&C.g[2]===C.k+1n,"one-step neighboring shape");
  let f=times(raised(reduced(C.ss),C.k),reduced(C.B[2]));for(let i=0;i<3;i++)f=times(f,lin(nd[i],C.e[i]+C.g[i]-C.h-C.k));
  f=reduced(f[0],f[1]*C.k**C.k*C.h**C.h);
  let cols=[f];for(let i=1;i<d;i++)cols.push(times(cols.at(-1),reduced([0n,1n])));
  const den=cols.reduce((x,q)=>x/gcd(x,q[1])*q[1],1n);
  const mat=Array.from({length:d},(_,i)=>cols.map(q=>q[0][i]*(den/q[1])));
  return {mat,den};
}
function timesMatrix(A,B){
  const cols=B[0].map((_,i)=>B.map(r=>r[i]));
  return A.map(r=>cols.map(c=>r.reduce((s,v,j)=>s+v*c[j],0n)));
}
function integerChar6(A){
  const trace=X=>X.reduce((s,r,i)=>s+r[i],0n);
  const trxy=(X,Y)=>X.reduce((s,r,i)=>s+r.reduce((t,x,j)=>t+x*Y[j][i],0n),0n);
  const Q=timesMatrix(A,A),U=timesMatrix(Q,A),V=timesMatrix(Q,Q);
  const ps=[0n,trace(A),trace(Q),trace(U),trace(V),trxy(Q,U),trxy(U,U),trxy(U,V)],co=[1n];
  for(let j=1;j<=6;j++){let v=0n;for(let s=1;s<=j;s++)v-=ps[s]*co[j-s];need(v%BigInt(j)===0n,"Newton identity");co.push(v/BigInt(j))}
  return co.reverse();
}
function sixPrediction(model,rep){
  const {P,D,h}=model,I=padd([0n,...D],pscale(W,-h)),q=nd.map(a=>padd(I,pscale(D,-a))),lead=P[6];
  function chartRow(j,i){
    const poly=pmul(pmul(q[(j+1)%3],q[(j+2)%3]),parts[i]);while(poly.length<9)poly.push(0n);
    for(let r=8;r>=6;r--){const top=poly.pop();for(let j=0;j<poly.length;j++)poly[j]*=lead;for(let j=0;j<6;j++)poly[r-6+j]-=top*P[j]}
    return poly;
  }
  const H=Array.from({length:6},(_,b)=>chartRow(Math.floor((b+3)/3),(b+3)%3)),h0=detExact(H);need(h0!==0n,"phase chart invertible");
  const adj=H.map((r,i)=>r.map((_,j)=>BigInt((i+j)%2?-1:1)*detExact(H.filter((_,a)=>a!==j).map(x=>x.filter((_,a)=>a!==i)))));
  const M=rep.mat[0].map((_,i)=>rep.mat.map(r=>r[i]));
  let A=timesMatrix(timesMatrix(H,M),adj),d=rep.den*h0;if(d<0n){d=-d;A=A.map(r=>r.map(v=>-v))}
  const g=A.flat().reduce(gcd,d);d/=g;A=A.map(r=>r.map(v=>v/g));
  // Verify all coefficients of the predicted matrix against the supplied phase septic.
  const norm=integerChar6(rep.mat).map((v,i)=>v*rep.den**BigInt(i)),ct=norm.reduce(gcd,0n),co=norm.map(v=>v/ct);
  need(integerChar6(A).every((v,i)=>v*co[6]===co[i]*d**BigInt(6-i)),"predicted matrix is phase norm");
  return [A,d,co];
}
function decimalAgreement(a,b){
  a=ab(a);b=ab(b);need(b>0n,"zero reference");
  if(a===0n)return 100000;
  let k=b.toString().length-a.toString().length;
  if(k>=0&&a*10n**BigInt(k)>b)k--;
  return k;
}

function neighborTie(C,z,power=20){
  const [guess,g,co]=sixPrediction(C,sixRepresentation(C)),[A,d]=sixTransfer(10n**BigInt(power),BigInt(z));
  const agreements=A.flatMap((r,i)=>r.map((v,j)=>decimalAgreement(v*g-guess[i][j]*d,guess[i][j]*d)));
  const den=1n<<32768n,U=A.map(r=>r.map(v=>fl(v*den,d))),max=U.flat().reduce((a,v)=>a>ab(v)?a:ab(v),0n)+2n;
  const p=integerChar6(U),digits=[];let fac=1n;
  for(let j=1;j<=6;j++){
   fac*=BigInt(7-j);const err=fac*BigInt(j)*max**BigInt(j-1),ref=co[6-j]*den**BigInt(j);
   digits.push(decimalAgreement(ab(p[6-j]*co[6]-ref)+err*ab(co[6]),ref));
  }
  need(Math.min(...agreements)>=power-2&&digits.every(v=>v>=power-2),"six-mode transfer discrepancy");
  return {z,power,steps:1004,matrix_entries:36,matrix_relative_digits:Math.min(...agreements),
    characteristic_relative_digits_X0_to_X5:digits.reverse(),phase_sha256:endpointHash("sha256").update(co.join(",")).digest("hex")};
}
function sieve(limit){let ok=Array(limit+1).fill(true),p=[];for(let i=2;i<=limit;i++)if(ok[i]){p.push(i);for(let j=i*i;j<=limit;j+=i)ok[j]=false}return p}
function neighborPhysical(endpoint){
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
   const n=95*m,h=191*m+3,d=432*m+10,K=d+n,z=endpoint,ss=[96,192,144].map(e=>e*m+4);
   const A=inverses.slice(0,K+1),B=A.map((t,i)=>i%2?mod(2*t):0),AB=conv(A,B).slice(0,K+1);
   const series=[A,B,AB],gf=series.map(r=>{let v=0;return r.slice(0,d+1).map(x=>v=mod(z*v+x))});
   let row=[];const inn=[0,1,2].map(i=>der(fac(ss.map((e,l)=>e-Number(i===l))),h));
   for(let j=0;j<3;j++){
     const U=fac(ss.map((_,l)=>n+(l===2?m:0)+1-Number(j===l)));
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
   const stack=nodes.map((_,i)=>Array.from({length:9},(_,k)=>mod((nodes[Math.floor(k/3)]-endpoint)*M[Math.floor(k/3)][i][k%3])));
   const J=prod(nodes.map((_,i)=>nodes.map((_,l)=>mod(-D*((i===l?t+ss:0)-s[l])))),stack);
   let sl,off;
   if((c>=3&&c<=5)||c===7){
     const a=c===7?endpoint:nodes[c-3];sl=nodes.map((_,i)=>nodes.map((_,l)=>Number(i===l)));off=sl.map(row=>row.map(x=>mod(-a*x)));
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
      const rhs=nodes.map((_,i)=>nodes.reduce((v,a,j)=>mod(v+(a-endpoint)*mY[j][i]),0));
      const J=nodes.map((_,i)=>mod(-dj*mod(rhs.reduce((v,x,l)=>mod(v+((i===l?t+ss:0)-s[l])*x),0))));
      const c=nodes.map((_,i)=>nodes.reduce((v,a,j)=>mod(v+(a-endpoint)*mod(ms[j][i].reduce((b,x,l)=>mod(b+x*J[l]),0)+(a-endpoint)*mY[j][i])),0));
      need(c[0]===c[1]&&c[0]===c[2],"physical constraints");
    }
  }
 const m=32,weights=m=>[96*m+4,192*m+4,144*m+4,95*m+1,95*m+1,96*m+1,-191*m-4,-95*m-1];
 const w=weights(m),X=physical(m),Y=physical(m+1);
 constraints(weights(m),X);constraints(weights(m+1),Y);
 for(const [order,cols] of [[m,X],[m+1,Y]]){
   const rows=sixConstraints(sixWeights(BigInt(order)),BigInt(endpoint));
   need(timesMatrix(rows,cols.map(r=>r.map(BigInt))).flat().every(x=>x%BigInt(p)===0n),"all three physical constraints");
 }
 need(solve(X,X.map(()=>[]),false)===4&&solve(Y,Y.map(()=>[]),false)===4,"rational rank sample");
 let V=X,steps=0;
 for(const [c,d]of sixPath)
   for(let j=0;j<Math.abs(d);j++){if(d<0)w[c]--;const U=unit(w,c);
     comparePhysicalUnit(w,c,d,endpoint,U);
     V=d<0?solve(U,V,true):prod(U,V);if(d>0)w[c]++;steps++}
 need(w.join()===weights(m+1).join()&&JSON.stringify(V)===JSON.stringify(Y),"septic physical transition");
 return {z:endpoint,prime:p,orders:[32,33],steps,rank:4,contact:[3040,3135],entries:36,constraints:3};
}




export function neighborReplay(makeGeom){
 const values=[],physical=[];
 for(const z of [39,80]){
   physical.push(neighborPhysical(z));
   const C=makeGeom(95,[96,192,144],[95,95,96],z);
   for(const power of [20,60,100])values.push(neighborTie(C,z,power));
 }
 return {physical,values};
}
