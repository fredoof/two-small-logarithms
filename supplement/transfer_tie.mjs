import {createHash as endpointHash} from "node:crypto";
// Exact finite evaluations of the order transfer. This module has no file or network inputs.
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
function unitAction(w,c,down,Y,z){
  const [s0,s1,s2,g0,g1,g2,eta,e]=w,s=[s0,s1,s2],g=[g0,g1,g2],u=1n+eta,ss=s0+s1+s2,f=u+ss;
  const t=u+e+g0+g1+g2, dj=t*(t+ss),x=nd.map(a=>a-z);
  const width=Y[0].length,r=Array.from({length:9},()=>Array(width));let den;
  if(down&&c===6){
    const h=nd.map((a,i)=>x[i]*(g[i]+s[i]+eta)),hp=h[0]*h[1]*h[2];den=2n*u*hp;
    need(den!==0n,"negative inner inverse singular");
    for(let j=0;j<width;j++){
      const P=Array(9),J=Array(3);
      for(let i=0;i<3;i++){
        const a=3*i,d=s0*Y[a][j]+s1*Y[a+1][j]+s2*Y[a+2][j];
        for(let l=0;l<3;l++)P[a+l]=u*Y[a+l][j]+d;
        J[i]=-P[a+i];
      }
      const sj=s0*J[0]+s1*J[1]+s2*J[2];
      for(let i=0;i<3;i++)for(let l=0;l<3;l++)if(i!==l)
        P[3*i+l]=(2n/(nd[l]-nd[i]))*(P[3*i+l]+J[l]);
      for(let i=0;i<3;i++){
        let rhs=-2n*(t*J[i]+sj);
        for(let l=0;l<3;l++)if(l!==i)rhs-=x[l]*g[l]*P[3*l+i]+x[i]*s[l]*P[3*i+l];
        for(let l=0;l<3;l++)r[3*i+l][j]=l===i?rhs*(hp/h[i]):P[3*i+l]*hp;
      }
    }
  }else if(down&&c===7){
    const xp=x[0]*x[1]*x[2],fac=e+1n;den=fac*xp;need(den!==0n,"negative outer inverse singular");
    for(let j=0;j<width;j++)for(let i=0;i<3;i++){
      const a=3*i;
      const m=g0*Y[i][j]+g1*Y[3+i][j]+g2*Y[6+i][j]+s0*Y[a][j]+s1*Y[a+1][j]+s2*Y[a+2][j]+eta*Y[a+i][j];
      for(let l=0;l<3;l++)r[3*l+i][j]=(fac*Y[3*l+i][j]+m)*(xp/x[l]);
    }
  }else{
    need(!down&&c!==6&&c!==7,"unsupported unit direction");
    const inner=c<3;den=inner?dj*f:dj;need(den!==0n,"positive unit singular");
    for(let j=0;j<width;j++){
      const T=nd.map((_,i)=>g0*x[0]*Y[i][j]+g1*x[1]*Y[3+i][j]+g2*x[2]*Y[6+i][j]+
        x[i]*(s0*Y[3*i][j]+s1*Y[3*i+1][j]+s2*Y[3*i+2][j]+eta*Y[4*i][j]));
      const st=s0*T[0]+s1*T[1]+s2*T[2];
      const J=T.map(v=>st-(t+ss)*v),sj=s0*J[0]+s1*J[1]+s2*J[2];
      for(let l=0;l<3;l++){
        const b=3*l,a=nd[l];
        const val=inner?dj*(s0*a*Y[b][j]+s1*(a-1n)*Y[b+1][j]+s2*(a+1n)*Y[b+2][j])+sj:0n;
        for(let i=0;i<3;i++)r[b+i][j]=inner?val+den*(nd[i]-nd[c])*Y[b+i][j]:dj*(a-nd[c-3])*Y[b+i][j]+J[i];
      }
    }
  }
  return [r,den];
}
function baseWeights(k,E,m){
 const n=BigInt(k)*m;
 return [...E.map(t=>BigInt(t)*m+4n),n+1n,n+1n,n+1n,-2n*n-4n,-n-1n];
}
function doStep(w,c,sg,Y,z){
  if(sg<0)w[c]--;
  const q=unitAction(w,c,sg<0,Y,z);
  if(sg>0)w[c]++;
  return q;
}
function pathOps(k,E){
  return k===63?[[7,-k],[0,E[0]],[1,E[1]],[2,E[2]],[6,-2*k],[3,k],[4,k],[5,k]]:
                [[7,-k],[0,E[0]],[1,E[1]],[2,E[2]],[3,k],[6,-2*k],[4,k],[5,k]];
}

function initialLift(w,z){
  const s=w.slice(0,3),g=w.slice(3,6),eta=w[6],e=w[7],t=1n+g[0]+g[1]+g[2]+eta+e,ss=s[0]+s[1]+s[2],d=t*(t+ss),x=nd.map(a=>a-z);
  function applyM(j,v){const a=v.map(t=>g[j]*t);a[j]+=s[0]*v[0]+s[1]*v[1]+s[2]*v[2]+eta*v[j];return a}
  const L=[[],[]];
  for(let col=0;col<9;col++){
    const j=Math.floor(col/3),v=nd.map((_,i)=>BigInt(i===col%3)),u=applyM(j,v),r=u.map(b=>x[j]*b),sr=s[0]*r[0]+s[1]*r[1]+s[2]*r[2],J=r.map(b=>sr-(t+ss)*b);
    const f=u.map(b=>d*x[j]*x[j]*b);
    for(let i=0;i<3;i++){const b=applyM(i,J);for(let h=0;h<3;h++)f[h]+=x[i]*b[h]}
    L[0].push(f[0]-f[1]);L[1].push(f[0]-f[2]);
  }
  const det=L[0][0]*L[1][1]-L[0][1]*L[1][0];
  need(det!==0n,"last-seven chart is singular");
  const Y=Array.from({length:9},(_,i)=>Array.from({length:7},(_,l)=>i===0?L[0][1]*L[1][l+2]-L[1][1]*L[0][l+2]:i===1?L[1][0]*L[0][l+2]-L[0][0]*L[1][l+2]:BigInt(i===l+2)*det));
  return [Y,det,L];
}
function transferAt(K,E,m,z){
  const w=baseWeights(K,E,m);let [Y,d]=initialLift(w,z);
  for(const [c,sl] of pathOps(K,E))for(let j=0;j<Math.abs(sl);j++){
    let [y,b]=doStep(w,c,Math.sign(sl),Y,z);
    // Remove common divisors known to divide this unit denominator. The scale stays exact.
    let h=b<0n?-b:b;
    for(let i=0;i<9&&h>1n;i++)for(let j=0;j<7&&h>1n;j++)h=gcd(h,y[i][j]%h);
    if(b<0n)h=-h;
    if(h!==1n){for(let i=0;i<9;i++)for(let j=0;j<7;j++)y[i][j]/=h}
    d*=b/h;Y=y;
  }
  need(w.join()===baseWeights(K,E,m+1n).join(),"whole order path");
  const L=initialLift(w,z)[2];for(const row of L)for(let j=0;j<7;j++){
    let v=0n;for(let i=0;i<9;i++)v+=row[i]*Y[i][j];need(v===0n,"next constraints on full actual transfer");
  }
  if(d<0n){Y=Y.map(r=>r.map(x=>-x));d=-d}
  return [Y.slice(2),d];
}

function timesMatrix(A,B){
  const cols=B[0].map((_,i)=>B.map(r=>r[i]));
  return A.map(r=>cols.map(c=>r.reduce((s,v,j)=>s+v*c[j],0n)));
}
function integerChar7(A){
  const trace=X=>X.reduce((s,r,i)=>s+r[i],0n);
  const trxy=(X,Y)=>X.reduce((s,r,i)=>s+r.reduce((t,x,j)=>t+x*Y[j][i],0n),0n);
  const Q=timesMatrix(A,A),U=timesMatrix(Q,A),V=timesMatrix(Q,Q);
  const ps=[0n,trace(A),trace(Q),trace(U),trace(V),trxy(Q,U),trxy(U,U),trxy(U,V)],co=[1n];
  for(let j=1;j<=7;j++){let v=0n;for(let s=1;s<=j;s++)v-=ps[s]*co[j-s];need(v%BigInt(j)===0n,"Newton identity");co.push(v/BigInt(j))}
  return co.reverse();
}
function predictedChart(model,rep,co){
  const {P,D,h}=model,I=padd([0n,...D],pscale(W,-h)),q=nd.map(a=>padd(I,pscale(D,-a))),lead=P[7];
  function chartRow(j,i){
    const poly=pmul(pmul(q[(j+1)%3],q[(j+2)%3]),parts[i]);while(poly.length<9)poly.push(0n);
    for(let r=8;r>=7;r--){const top=poly.pop();for(let j=0;j<poly.length;j++)poly[j]*=lead;for(let j=0;j<7;j++)poly[r-7+j]-=top*P[j]}
    return poly;
  }
  const H=Array.from({length:7},(_,b)=>chartRow(Math.floor((b+2)/3),(b+2)%3)),h0=detExact(H);need(h0!==0n,"phase chart invertible");
  const adj=H.map((r,i)=>r.map((_,j)=>BigInt((i+j)%2?-1:1)*detExact(H.filter((_,a)=>a!==j).map(x=>x.filter((_,a)=>a!==i)))));
  const M=rep.mat[0].map((_,i)=>rep.mat.map(r=>r[i]));
  let A=timesMatrix(timesMatrix(H,M),adj),d=rep.den*h0;if(d<0n){d=-d;A=A.map(r=>r.map(v=>-v))}
  const g=A.flat().reduce(gcd,d);d/=g;A=A.map(r=>r.map(v=>v/g));
  // Verify all coefficients of the predicted matrix against the supplied phase septic.
  const chi=integerChar7(A);need(chi.every((v,i)=>v*co[7]===co[i]*d**BigInt(7-i)),"predicted matrix not the certified septic");
  return [A,d];
}
function decimalAgreement(a,b){
  a=ab(a);b=ab(b);need(b>0n,"zero reference");
  if(a===0n)return 100000;
  let k=b.toString().length-a.toString().length;
  if(k>=0&&a*10n**BigInt(k)>b)k--;
  return k;
}
function compareAt(K,E,power,target,co,z=80){
  const [A,d]=transferAt(K,E,10n**BigInt(power),BigInt(z)),[T,e]=target;
  let matrixDigits=100000;for(let i=0;i<7;i++)for(let j=0;j<7;j++){
    const b=T[i][j]*d;const digits=decimalAgreement(A[i][j]*e-b,b);
    if(digits<matrixDigits)matrixDigits=digits;
  }
  const P=32768n,den=1n<<P,scaled=A.map(r=>r.map(v=>fl(v*den,d)));
  const max=scaled.flat().reduce((s,x)=>ab(x)>s?ab(x):s,0n)+2n;
  const ai=integerChar7(scaled),digits=[];let fac=1n;
  for(let j=1;j<=7;j++){
    fac*=BigInt(8-j);
    const error=fac*BigInt(j)*max**BigInt(j-1);
    const ref=co[7-j]*den**BigInt(j);
    digits.push(decimalAgreement(ab(ai[7-j]*co[7]-ref)+error*ab(co[7]),ref));
  }
  need(matrixDigits>=power-1&&digits.every(v=>v>=power-1),"transfer versus phase at order 10^"+power);
  return {order_power:power,matrix_entries:49,matrix_relative_digits:matrixDigits,
    characteristic_relative_digits_X0_to_X6:digits.reverse(),absolute_fractional_bits:Number(P)};
}

export function comparePhysicalUnit(weights,c,sg,z,base,p=65537){
  const [A,d]=unitAction(weights.map(BigInt),c,sg<0,ident(9),BigInt(z));
  const P=BigInt(p),res=v=>Number((v%P+P)%P),den=res(d);
  need(den!==0,"tie denominator at physical check");const U=A.map(r=>r.map(res));
  for(let i=0;i<9;i++)for(let j=0;j<9;j++){
    if(sg>=0){need((U[i][j]-den*base[i][j])%p===0,"positive physical unit tie");continue}
    let val=0;for(let l=0;l<9;l++)val+=U[i][l]*base[l][j];
    need((val-(i===j?den:0))%p===0,"inverse physical unit tie")
  }
}

function endpointRepresentation(C){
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
  return {mat,den};
}

/** Compare seven supplied phase eigenvalues, encoded by their primitive polynomial,
 * with the literal rational order transfer in its last seven coordinates. */
export function checkActualTransfer(K,E,model,representation,certifiedCoefficients,powers=[20,60,100]){
  const co=certifiedCoefficients.map(BigInt);
  need(co.length===8&&co[7]>0n,"primitive degree-seven phase polynomial");
  const target=predictedChart(model,representation,co);
  const results=powers.map(power=>({...compareAt(K,E,power,target,co),z:80}));
  if(K===95){
    const even={...model,P:padd(model.P,pscale(model.ss,39n))};
    need(even.P.join()==="377856,-19363200,-181765660,213927368,695518904,-610167184,-1256959132,14172488","even point polynomial");
    const rep=endpointRepresentation(even),raw=integerChar7(rep.mat).map((v,i)=>v*rep.den**BigInt(i));
    const content=raw.reduce(gcd,0n),phase=raw.map(v=>v/content);
    need(endpointHash("sha256").update(phase.join(","),"utf8").digest("hex")==="e4433b5925518313ebc7eff2b61a0090fdd68c482939ee3ecb6b6714e998a700","even phase norm");
    const prediction=predictedChart(even,rep,phase);
    for(const power of powers)results.push({...compareAt(K,E,power,prediction,phase,41),z:41});
  }
  return results;
}
export function describeTie(k,evidence){
  return [...new Set(evidence.map(r=>r.z))].map(z=>{
    const rows=evidence.filter(r=>r.z===z);
    const m=rows.map(r=>r.matrix_relative_digits).join("/"),p=rows.map(r=>Math.min(...r.characteristic_relative_digits_X0_to_X6)).join("/");
    return "FINITE TRANSFER TIE k="+k+" z="+z+" at m=10^(20,60,100). Relative digits: 49 entries "+m+", seven characteristic coefficients "+p+".";
  }).join("\n");
}
export {doStep as checkedUnitStep};
