// Integer identities for Section 3 of branches.md. No external dependencies.
"use strict";
const check = (b) => { if (!b) throw Error("check failed"); };
const mul = (p,q) => {
  const r = Array(p.length + q.length - 1).fill(0n);
  for (let i=0; i<p.length; i++)
    for (let j=0; j<q.length; j++) r[i+j] += p[i]*q[j];
  return r;
};
const coeff = [-22n,200n,-349n,0n,360n,-100n];
const got = [0n,0n,0n,0n,0n,0n];
for (let i=0; i<=5; i++) {
  let term=[coeff[i]];
  for(let j=0; j<5; j++) term=mul(term,j<i?[1n,4n]:[4n,4n]);
  term.forEach((x,j)=>{got[j]+=x;});
}
const expected = [7676n,73744n,85952n,20672n,116224n,91136n];
check(got.every((x,i)=>x>0n && x===expected[i]));
console.log("Section 3 polynomial coefficients",got.map(String).join(" "));
// Bound the scaled outermost flat nodes by 12/5 for m = 2,3.
for(const [m,B] of [[2n,5n],[3n,8n]])
  check(34n*33n*B*5n < 12n*25n*50n*m);
check(24n**2n < 15n**2n*3n); // (12/5)*2/(3 sqrt(3)) < 1
// For m >= 4 bound b by 18/5 and c by 11/50.
check(34n*33n*4n*5n < 18n*25n*50n);
check(34n*33n*3n*50n < 11n*25n*50n*4n*4n);
// D[j] = 4^j j! L_j^(1)(3/4).
const d = [1n,5n];
for(let j=2n;j<=4n;j++)
  d.push((8n*j-3n)*d[j-1n]-16n*j*(j-1n)*d[j-2n]);
check(d[4]<0n);
console.log("4^4 4! L_4^(1)(3/4)",String(d[4]));
console.log("Scale inequalities checked");
