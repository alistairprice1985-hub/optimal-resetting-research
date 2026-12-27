"use strict";
/* Exact arithmetic supplement. Run with node frequency.js.
   Every decision about a mathematical inequality uses rational BigInt arithmetic.
   AI utilising a research process developed by Alistair David Bates Price. */
(function run(print) {
function check(val, msg) {
  if (!val) throw new Error(msg || "failed exact comparison");
}
const gcd = (a,b) => { while(b) [a,b]=[b,a%b]; return a<0n ? -a : a; };
function rat(n,d=1n) {
  n=BigInt(n); d=BigInt(d);
  check(d!==0n,"zero denominator");
  const g=gcd(n,d)*(d<0n ? -1n : 1n);
  return [n/g,d/g];
}
function q(x) {
  if (Array.isArray(x)) return x;
  if (typeof x==="string") {
    const [a,b=""]=x.split(".");
    return rat(BigInt(a+b),10n**BigInt(b.length));
  }
  return rat(x);
}
function add(...args) {
  return args.map(q).reduce(([a,b],[c,d])=>rat(a*d+c*b,b*d),[0n,1n]);
}
function mul(...args) {
  return args.map(q).reduce(([a,b],[c,d])=>rat(a*c,b*d),[1n,1n]);
}
const sub=(a,b)=>add(a,mul(-1,b));
const div=(a,b)=>mul(a,rat(q(b)[1],q(b)[0]));
const pow=(x,n)=>rat(q(x)[0]**BigInt(n),q(x)[1]**BigInt(n));
const lt=(x,y)=>sub(x,y)[0]<0n;
const eq=(x,y)=>sub(x,y)[0]===0n;
const vec=(n,f)=>Array.from({length:n},(_,i)=>f(i));
const fact=n=>n<2?1n:BigInt(n)*fact(n-1);
const choose=(n,k)=>k<0||k>n ? 0n : fact(n)/fact(k)/fact(n-k);
function sum(...xs) {
  return vec(Math.max(...xs.map(x=>x.length)),i=>add(...xs.map(x=>x[i]||0)));
}
const scale=(c,a)=>a.map(x=>mul(c,x));
const diff=(a,b)=>sum(a,scale(-1,b));
function times(a,b) {
  return vec(a.length+b.length-1,k=>add(...a.map((x,i)=>mul(x,b[k-i]||0))));
}
// Coefficient k in the Bernstein basis of degree n over [lo,hi].
function bern(p,lo,hi) {
  let n=p.length-1;
  return vec(n+1,k=>add(...p.map((a,j)=>mul(div(a,choose(n,j)),
    add(...vec(j+1,i=>mul(choose(k,i),choose(n-k,j-i),pow(hi,i),pow(lo,j-i))))))));
}

// Moments of the normalized tilted probability, as polynomials in w.
let u=[[q(1)],[q(0),q(2)]]
for(let j=2;j<8;j++)u.push([q(0),...scale(j,diff(scale(2,u[j-1]),scale(j-1,u[j-2])))])
// Divide the Taylor minorant by the squared product of the chosen factors.
function cert(nodes,N,l,r){
 let A=[q(1)]
 for(let t of nodes)A=times(A,[mul(t,t),mul(-2,t),1])
 let P=vec(N+1,i=>div(1,fact(i))),Q=[]
 for(let k=N;k>=A.length-1;k--){let x=P.pop();Q.unshift(x);for(let j=1;j<A.length;j++)P[k-j]=sub(P[k-j],mul(A[A.length-1-j],x))}
 let D=diff(times([1,-1],sum(...P.map((v,i)=>scale(v,u[i])))),[div(10001,10000)])
 let m=D.length-1
 let bernco=bern(D,l,r).map((x,i)=>div(mul(x,choose(m,i)),pow(sub(r,l),m)))
 let small=bern(D,l,r).reduce((a,b)=>lt(a,b)?a:b)
 check(Q.every(t=>lt(0,t))&&lt(0,small), "negative Bernstein coefficient")
 return {P,Q,D,bernco,nodes,N,l,r,m}
}
const v2=div(40000,42209),v3=div(40000,40961),v4=div(64,65)
const docs=()=>[cert([1,3],6,div(3,4),div(4,5)),cert(["1.2","4.3"],13,div(4,5),v2),cert(["0.9","3.2","7.3"],13,v2,v3),cert(["0.7","2.5","5.5","10.3"],14,v3,v4)]
// In qW, the entry indexed by i is the polynomial in w multiplying x^i.
// Sc is the quotient (K-Q(x))/(8-x). Dc is the expansion of D about lo.
function upper(n,N){
 let nodes=n==2?["1.2","4.3"]:["0.9","3.2","7.4"],X=[q(1)]
 let qW=n==2?[[0,-2,-8,16],[0,10,-16],[-1,2]]:[[0,0,216,-480,-576,2304,-1536],[0,-60,-312,2208,-4032,2304],[0,108,-528,960,-576],[-5,24,-48,32]]
 qW=qW.map(l=>l.map(q))
 let lead=qW[n],lo=n===2?div(10000,10529):div(2500,2549)
 for(let t of nodes)X=times(X,[mul(-1,t),1])
 let A=times(X,X)
 let R=vec(N+1,i=>div(i===N?2:1,fact(i))),Q=[]
 for(let k=N;k>=A.length-1;k--){let x=R.pop();Q.unshift(x);for(let j=1;j<A.length;j++)R[k-j]=sub(R[k-j],mul(A[A.length-1-j],x))}
 let K=add(...Q.map((c,i)=>mul(c,pow(8,i))))
 let Y=X.slice(0,-1).map((c,i)=>diff(scale(c,lead),qW[i]))
 let L=times(lead,lead)
 let co=R.map((c,i)=>sum(scale(c,L),...Y.map((v,j)=>Y[i-j]?scale(K,times(v,Y[i-j])):[0])))
 let D=diff(L,times([1,-1],sum(...co.map((c,i)=>times(c,u[i])))))
 let Dc=sum(...D.map((c,j)=>vec(j+1,k=>mul(c,choose(j,k),pow(lo,j-k)))))
 let Sc=vec(Q.length-1,k=>add(...Q.slice(k+1).map((c,i)=>mul(c,pow(8,i)))))
 return {X,Q,R,Y,L,co,K,D,Dc,Sc,lo,lead,qW,n,N}
}

function everyNonnegative(p){return p.every(x=>!lt(x,0))}
function same(a,b){return diff(a,b).every(x=>eq(x,0))}
function multiplyAll(ps){return ps.reduce((a,b)=>times(a,b),[q(1)])}
function asText(x){const [n,d]=q(x);return String(n)+(d===1n?"":"/"+d)}
for (const a of docs()){
  const {P,Q,D,bernco,nodes,N,l,r,m}=a;
  const S=multiplyAll(nodes.map(t=>[mul(t,t),mul(-2,t),q(1)]));
  const T=vec(N+1,i=>div(1,fact(i)));
  check(same(sum(P,times(Q,S)),T),"Taylor minorant");
  check(everyNonnegative(Q)&&everyNonnegative(bernco),"sign");
  const bz=bern(D,l,r);
  const min=bz.reduce((x,y)=>lt(x,y)?x:y);
  check(lt(0,min));
  print("Minorant, degree "+N+", nodes "+nodes.join(", ")+".");
  print("  w in ["+asText(l)+", "+asText(r)+"]. Mass exceeds 10001/10000.");
}
for (const n of [2,3]){
  const {X,Q,R,Y,L,co,K,D,Dc,Sc,lo,lead,qW,N}=upper(n,15);
  const T=vec(N+1,i=>div(i===N?2:1,fact(i)));
  check(same(sum(R,times(Q,times(X,X))),T),"Taylor majorant");
  check(same(diff([K],Q),times([8,-1],Sc)),"quotient bound");
  check(everyNonnegative(Sc)&&lt(0,K));
  check(Dc.every(c=>lt(0,c)),"positive shifted expansion");
  let rec=sum(...Dc.map((v,i)=>scale(v,multiplyAll(vec(i,()=>[mul(-1,lo),1])))));
  check(same(D,rec),"mass polynomial");
  for(let k=0;k<n;k++){
    const moment=sum(...qW.map((p,j)=>times(p,u[k+j])));
    check(moment.every(x=>eq(x,0)),"orthogonality");
  }
  for(let k=0;k<=n;k++){
    const v=Y[k]||[q(0)];
    check(same(sum(v,qW[k]),scale(X[k],lead)),"residual degree");
  }
  const leadShift=sum(...lead.map((v,j)=>vec(j+1,k=>mul(v,choose(j,k),pow(lo,j-k)))));
  check(leadShift.every(c=>lt(0,c)),"positive leading coefficient");
  print("Majorant, "+n+" sites. Orthogonality, reduction and Taylor identities passed.");
  print("  w >= "+asText(lo)+". Positive mass deficit after scaling.");
}
print("All four minorants and both majorants passed.");
})(line=>console.log(line));
