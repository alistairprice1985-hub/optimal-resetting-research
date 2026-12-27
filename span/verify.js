"use strict";
/* Exact arithmetic supplement. Run with node verify.js.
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
const dot=(a,b)=>add(...a.map((x,i)=>mul(x,b[i])));
function sum(...xs) {
  return vec(Math.max(...xs.map(x=>x.length)),i=>add(...xs.map(x=>x[i]||0)));
}
const scale=(c,a)=>a.map(x=>mul(c,x));
const diff=(a,b)=>sum(a,scale(-1,b));
function times(a,b) {
  return vec(a.length+b.length-1,k=>add(...a.map((x,i)=>mul(x,b[k-i]||0))));
}
function det(mat) {
  if(mat.length===0) return [q(1)];
  return sum(...mat[0].map((a,i)=>scale(i%2===0?1:-1,times(a,
    det(mat.slice(1).map(row=>row.filter((_,k)=>i!==k)))))));
}
// Coefficient k in the Bernstein basis of degree n over [lo,hi].
function bern(p,lo,hi) {
  let n=p.length-1;
  return vec(n+1,k=>add(...p.map((a,j)=>mul(div(a,choose(n,j)),
    add(...vec(j+1,i=>mul(choose(k,i),choose(n-k,j-i),pow(hi,i),pow(lo,j-i))))))));
}
function lower(p,lo,hi,level=0) {
  let m=bern(p,lo,hi).reduce((a,b)=>lt(a,b)?a:b);
  check(lt(level,m),"Bernstein bound");
  return m;
}
function floor1000(a) {
  const [n,d]=mul(1000,a);
  check(n>0n);
  return String(n/d);
}
function gaussian(n,nu) {
  const w=div(1,add(1,pow(nu,2)));
  const u=[q(1),mul(2,w)];
  for (let k=2;k<2*n;k++)
    u.push(mul(k,w,sub(mul(2,u[k-1]),mul(k-1,u[k-2]))));
  // Solve for the monic orthogonal polynomial.
  const H=vec(n,i=>u.slice(i,i+n+1));
  for (let i=0;i<n;i++) {
    const pivot=H[i][i];
    check(lt(0,pivot));
    H[i]=H[i].map(v=>div(v,pivot));
    for (let k=0;k<n;k++) if (k!==i) {
      const a=H[k][i];
      H[k]=H[k].map((v,j)=>sub(v,mul(a,H[i][j])));
    }
  }
  const coeff=H.map(r=>r[n]);
  for (let j=2*n;j<=33;j++) u.push(dot(coeff,u.slice(j-n,j)));
  const mass=mul(sub(1,w),add(...vec(33,j=>div(u[j],fact(j)))));
  const upper=add(mass,mul(2,sub(1,w),div(u[33],fact(33))));
  return {mass,upper};
}
for (const [n,nu,lo,hi] of [[2,"0.23","0.973","0.974"],[2,"0.235","1.0007","1.0008"],
     [3,"0.14","0.883","0.884"], [3,"0.155","1.019","1.020"],
     [4,"0.125","1.149","1.150"]]) {
  let {mass,upper}=gaussian(n,nu);
  check(lt(lo,mass)&&lt(mass,hi));
  if (nu==="0.23" || nu==="0.14") check(lt(upper,hi));
  print("PASS. Truncated mass at n="+n+", frequency "+nu+" lies in ("+lo+", "+hi+").");
}

// The normalized continuous moments as polynomials in w=1/(1+nu^2).
const W=t=>div(1,add(1,pow(t,2)));
const u=[[1],[0,2]];
for (let k=2;k<=5;k++)
  u.push([q(0),...scale(k,diff(scale(2,u[k-1]),scale(k-1,u[k-2])))]);
const c3=sum(u[3],scale("-9.8",u[2]),scale("28.81",u[1]),["-22.188"]);
lower(scale(-1,c3),W("0.235"),W("0.22"),"0.04");
check(lt(pow("1.732",2),3));
check(lt(mul("1.268","0.22"),"0.282")&&eq(mul("1.2","0.235"),"0.282"));
print("PASS. The three-site fast contact gives nu a < 0.282.");
for (let [n,f,g,z,sign] of [[2,"0.23","0.235","1.18",1],[2,"0.23","0.235","4.30",-1],
        [3,"0.14","0.155","0.90",1],[3,"0.14","0.155","7.36",-1]]) {
  let margins=[];
  for (let j=1;j<=n;j++) {
    let mat=vec(j,i=>vec(j,k=>scale(sign,diff(u[i+k+1],scale(z,u[i+k])))));
    let val=lower(det(mat),W(g),W(f));
    margins.push(floor1000(val));
  }
  print("PASS. Leading minors at "+z+", Bernstein minima times 1000 rounded down, "+margins.join(", ")+".");
}
check(lt(div("4.30","1.18"),"3.7"));
check(lt(pow("3.2",2),mul(4,"2.7")));
check(lt(div("7.36","0.9"),"8.2"));
check(lt(mul("1.36","0.282"),"0.384"));
check(lt(mul("8.2","0.384"),"3.15"));
function lag(n,x) {
  let L=[q(1),sub(2,x)];
  for(let j=2;j<=n;j++)
    L.push(div(sub(mul(sub(2*j,x),L[j-1]),mul(j,L[j-2])),j));
  return L;
}
function lowerFirst(n,x) {check(lag(n,x).every(t=>lt(0,t)));}
function upperFirst(n,x) {check(lt(lag(n,x)[n],0));}
function upperLast(n,x) {check(lag(n,x).every((t,j)=>lt(0,mul((-1)**j,t))));}
const rows=[
 [4,"0.936","10.954","0.617","0.155"],
 [5,"0.744","14.261","0.527","0.125"],
 [6,"0.618","17.646","0.461","0.132"],
 [7,"0.528","21.093","0.409","0.110"],
 [8,"0.462","24.586","0.368",div("0.66",7)],
 [9,"0.410","28.119","0.334","0.0825"],
 [10,"0.369","31.683","0.306",div("0.66",9)]
];
for (const [m,a,b,l,nu] of rows) {
  upperFirst(m-1,a);
  upperLast(m,b);
  lowerFirst(m+1,l);
  if (m>=6) check(eq(nu,div("0.66",m-1)));
  let c=mul("1.36",nu,a);
  let h=mul(c,div(b,mul(l,sub(1,div(mul("0.66",l),mul("3.14",m))))));
  check(lt(c,m<6?"0.22":"0.12"));
  check(lt(h,m<6?"4":"4.36"));
  print("PASS. Bounds on a and B for m="+m+".");
}
upperFirst(11,"0.31");
check(lt(mul("1.36",1,"0.066"),"0.12"));
check(lt(div(mul("1.36","0.66",4,"1.2"),sub(1,div(mul("0.66","0.31"),mul(11,"3.14")))),"4.36"));
print("PASS. Scale constants above ten.");

for (const [B,C] of [["3.15","0.384"],[4,"0.22"],["4.36","0.12"]]) {
  const p=[mul(-1,C),2,sub(div(C,2),B),0,B,-1];
  let grid=[C,"0.5","0.6","0.67","0.75",1],steps=[];
  for (let j=0;j+1<grid.length;j++) {
    const val=lower(p,grid[j],grid[j+1],"0.007");
    steps.push(floor1000(val));
  }
  if (C==="0.384") {
    check(lt(0,sub(sub(mul(2,B),C),mul(4,sub(B,C),pow(C,2)))));
  } else check(lt(mul(C,B),1));
  print("PASS. At ("+B+", "+C+") Bernstein minima times 1000 rounded down, "+steps.join(", ")+".");
}
print("All finite rational checks passed.");
})(s=>console.log(s));
