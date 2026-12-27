// Diagnostic for the slow double / fast quadruple three-site branch.
// Rounded seed from Aoireumhal's example at nu = 0.14 in finite-layouts.zh-CN.md.
// These floating-point checks are independent of the analytic proof.
"use strict";
const point = (v0)=>{
let nu=.14,s=.78019930400289, X=[.9738812470,3.4171834817,7.9135632844],P=[.0316749367,.2129582774,.7553667859]
function solve(A) {
let n=A.length;
for (let i=0;i<n;i++){
 let k=i; for(let j=i+1;j<n;j++)if(Math.abs(A[j][i])>Math.abs(A[k][i]))k=j;
 [A[i],A[k]]=[A[k],A[i]]
 let d=A[i][i];if(!d)throw Error("singular")
 for(let a=i;a<=n;a++)A[i][a]/=d;
 for(let j=0;j<n;j++)if(i!==j){let b=A[j][i];for(let a=i;a<=n;a++)A[j][a]-=b*A[i][a]}
}
return A.map(l=>l[n])
}
// The Newton solve uses fast center one, frequency nu and variable slow center.
// For the derivative solve the time unit is held at its current value.
// Then the fast center has velocity -1/nu. This changes the units of
// the sites, but has no effect on the span or its derivative.
function equations(newton){
const M=[[1,1,1,0,0,0,0,newton?1-P.reduce((a,b)=>a+b,0):0]]
for(let [z,N] of [[s,2],[1,4]]) {
 let r=[nu**2/(nu**2+z*z)]
 for(let k=1;k<=N;k++)r.push(-(2*k*z*r[k-1]+k*(k-1)*(r[k-2]||0))/(nu**2+z*z))
 let f=(i,k)=>(-X[i])**k*Math.exp(-X[i]*z)
 let D=k=>P.reduce((a,p,i)=>a+p*f(i,k),0)-r[k]
 for(let k=0;k<N;k++) {
  let d=D(k+1)
  M.push([...X.map((x,i)=>f(i,k)),...P.map((p,i)=>-p*(z*f(i,k)+(k?k*f(i,k-1):0))),N===2?d:0,newton?-D(k):N===4?d/nu:0])
 }
}
return M
}
let steps=Math.ceil(Math.abs(v0-.14)/0.0002)+1;for(let step=0;step<=steps;step++){nu=.14+(v0-.14)*step/steps;for(let i=0;i<6;i++) {
 let v=solve(equations(true)); X=X.map((x,j)=>x+v[j+3]);P=P.map((p,j)=>p+v[j]);s+=v[6]
}
}let u=solve(equations(false)),R=X[2]/X[0],Rprime=(u[5]-R*u[3])/X[0]
return {X,P,s,R,Rprime,velocities:u.slice(3,6),slowSpeed:u[6],maxResidual:Math.max(...equations(true).map(r=>Math.abs(r[7])))}
}
console.log("nu       s          span        d(span)/d(nu)");
for(const nu of [.02,.04,.06,.08,.10,.12,.13,.14,.145]){
  const {P,X,s,R,Rprime,velocities,slowSpeed,maxResidual}=point(nu);
  if (!(maxResidual<1e-10 && s>0 && s<1 && P.every(w=>w>0)
        && X[0]>0 && X[0]<X[1] && X[1]<X[2] && Rprime<0
        && velocities.every(w=>w>0) && slowSpeed>0))
    throw Error("diagnostic failed at "+nu);
  if (nu===.14 && !(Math.abs(R-8.12579902186315)<1e-7
        && Math.abs(Rprime+9.74413232156)<1e-6))
    throw Error("benchmark mismatch");
  console.log(nu.toFixed(3),s.toFixed(8),R.toFixed(8),Rprime.toFixed(6));
}
