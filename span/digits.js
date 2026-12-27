"use strict";
/* Certified brackets for the first nine optimal resetting thresholds.
   Run node digits.js. No external package or floating-point decision.
   AI utilising a research process developed by Alistair David Bates Price.

   Data are lower integer endpoints. Add one in each column for the
   upper endpoint. Divisors for n (frequency), l and h (near and far
   nodes), and d (span) are respectively 10^98, 10^45, 10^45, 10^40.
   The data alone are guesses. We check strict inequalities below. */
(function checkDigits(print) {
const cases=[
  {
    "m": 2,
    "n": "23485844427211631819831069205242114877220587416885035065818287195435135762745996427772098229332577",
    "l": "1183983562010388855178050068557564755029599829",
    "h": "4281058716003038972309201998717579415998862159",
    "d": "36158092505387966303994182342375811567118"
  },
  {
    "m": 3,
    "n": "15279860923266282985684773372525236750416316253250576198584137207804829727321762928552041611062793",
    "l": "902210724653716161647839094184056128728735936",
    "h": "7273459349584310040503999098489696150725424240",
    "d": "80618187645419395633864335198500966461422"
  },
  {
    "m": 4,
    "n": "11286896282311204890763098001892614144641455481379560977505563886045128670540898923656714826403873",
    "l": "725518489267204575548331675801726845220734454",
    "h": "10443302237204661220189443380643657680580897916",
    "d": "143942606448978434155900059371480771592309"
  },
  {
    "m": 5,
    "n": "8929055144136212748410592522346247218139587123189071998676318899770657725272539982536088510797207",
    "l": "606112167391581149141577393234093403130289296",
    "h": "13730216449517932898449161229287156742534613070",
    "d": "226529299165965638341733896045405486481771"
  },
  {
    "m": 6,
    "n": "7375488212235116285505515712891142624546025951900982570589589642458631419363399455713546888189753",
    "l": "520305697512949522187833695836188548261098428",
    "h": "17100838613730050156273996558509910526932803286",
    "d": "328669063119464291926997300035964953501522"
  },
  {
    "m": 7,
    "n": "6276210567038793223374557964604285948657221293701525629878634804073922223086462893546832141271375",
    "l": "455735098646086207209491301041862709403618828",
    "h": "20534675864163174342692804193596972204934398048",
    "d": "450583593959919010175824806228759770756446"
  },
  {
    "m": 8,
    "n": "5458258714250060914345263751303958111077185921841588924473933930849984835407937411350639119030629",
    "l": "405405648987160185792305929036034149373065281",
    "h": "24018173740252577164433656361443607012591008349",
    "d": "592447929629447992690678286779795110241978"
  },
  {
    "m": 9,
    "n": "4826406710298673862934413403192028805608306348401460174516518238280380152948964559689921708935446",
    "l": "365081019739260135974640757480726667642814159",
    "h": "27541864296797998855272430508109443228894557071",
    "d": "754404168052020969895319444302883653294845"
  },
  {
    "m": 10,
    "n": "4323947852072417994689362800908013902616521285451459657174654806243562188157160226116260907453219",
    "l": "332050381345609266078702300320909794438908866",
    "h": "31098851350386918346493295999127501746770520064",
    "d": "936570264559286326189946353592505561125101"
  }
];

function check(cond,msg) {
  if (!cond) throw new Error(msg || "failed strict comparison");
}
// Store both endpoints of a closed interval in integer units of 10^-360.
const unit=10n**360n;
const vec=(n,f)=>Array.from({length:n},(_,i)=>f(i));
const down=(a,b)=>a/b-(a<0n && a%b!==0n ? 1n:0n); // b>0
const up=(a,b)=>-down(-a,b);
const imin=(a,b)=>a<b?a:b, imax=(a,b)=>a>b?a:b;
const point=x=>[x,x];
const one=point(unit);
const add=([a,b],[c,d])=>[a+c,b+d];
const sub=([a,b],[c,d])=>[a-d,b-c];
const mult=([a,b],n)=>[a*BigInt(n),b*BigInt(n)]; // n nonnegative
const byNat=([a,b],n)=>[down(a,n),up(b,n)];       // n positive
function mul([a,b],[c,d]) {
  let p=[a*c,a*d,b*c,b*d];
  return [down(p.reduce(imin),unit),up(p.reduce(imax),unit)];
}
function div([a,b],[c,d]) {
  check(c>0n,"uncertified divisor");
  return [down(a*unit,a<0n?c:d),up(b*unit,b<0n?d:c)];
}
function moments(n,f) {
  const w=div(one,add(one,mul(f,f)));
  const u=[one,mult(w,2)];
  for (let j=2;j<2*n;j++)
    u.push(mult(mul(w,sub(mult(u[j-1],2),mult(u[j-2],j-1))),j));
  return {w,u};
}
// Elimination without pivoting. A positive pivot sequence certifies
// positive definiteness of each symmetric matrix in the family.
// A negative last pivot after positive predecessors implies indefiniteness.
function eliminate(A,wantPositive=true) {
  const n=A.length;
  for (let k=0;k<n;k++) {
    let pivot=A[k][k];
    if (k===n-1 && !wantPositive) {
      check(pivot[1]<0n,"expected negative final pivot");
      return;
    }
    check(pivot[0]>0n,"expected positive pivot");
    for(let i=k+1;i<n;i++) {
      const factor=div(A[i][k],pivot);
      for(let j=k+1;j<A[i].length;j++)
        A[i][j]=sub(A[i][j],mul(factor,A[k][j]));
    }
  }
}
function coefficients(n,u) {
  let A=vec(n,i=>u.slice(i,i+n+1));
  eliminate(A);
  const d=[];
  for (let i=n-1;i>=0;i--) {
    let v=A[i][n];
    for (let j=i+1;j<n;j++) v=sub(v,mul(A[i][j],d[j]));
    d[i]=div(v,A[i][i]);
  }
  return d;
}
// Discrete moments with respect to the normalized n-node rule.
// The continuous and discrete moments agree through order 2n-1.
function mass(n,f) {
  const {w,u}=moments(n,f), d=coefficients(n,u);
  const N=300;
  let total=point(0n),fact=1n,term;
  for (let j=0;j<=N+1;j++) {
    if (j>=2*n) {
      let v=point(0n);
      for (let i=0;i<n;i++) v=add(v,mul(d[i],u[j-n+i]));
      u.push(v);
    }
    check(u[j][0]>0n,"discrete moment sign");
    if (j>0) fact*=BigInt(j);
    term=byNat(u[j],fact);
    if(j<=N) total=add(total,term);
  }
  // All nodes are at most 4n. Beyond the first omitted term every
  // successive ratio is at most 4n/(N+2)<1/2.
  check(8*n<N+2);
  return mul(sub(one,w),add(total,[0n,2n*term[1]]));
}

// Check both sides of both extreme-node brackets for every frequency
// in the normalization bracket. Use K-zH for the least node and zH-K
// for the largest. The generalized eigenvalues are the quadrature nodes.
function shifted(n,u,z,isNear,wantPositive) {
  const A=vec(n,i=>vec(n,j=>{
    let f=u[i+j+1],g=mul(point(z),u[i+j]);
    return isNear?sub(f,g):sub(g,f);
  }));
  eliminate(A,wantPositive);
}
function box(s,k) {
  const z=BigInt(s),f=unit/(10n**BigInt(k));
  check(z>0n);
  return [z*f,(z+1n)*f];
}
function decimal(x,k) {
  const u=String(x);
  return u.slice(0,-k)+"."+u.slice(-k);
}
check(cases.length===9);
for(let i=0;i<cases.length;i++) {
  const {m,n,l,h,d}=cases[i];
  check(m===i+2);
  const freq=box(n,98),a=box(l,45),b=box(h,45),span=box(d,40);
  check(100n*BigInt(m)*freq[1]<66n*unit);
  check(mass(m,point(freq[0]))[1]<unit,"mass at left");
  check(mass(m,point(freq[1]))[0]>unit,"mass at right");
  const {u}=moments(m,freq);
  shifted(m,u,a[0],true,true);
  shifted(m,u,a[1],true,false);
  shifted(m,u,b[0],false,false);
  shifted(m,u,b[1],false,true);
  check(span[0]*a[1]<b[0]*unit && b[1]*unit<span[1]*a[0],"ratio");
  print("PASS. "+decimal(d,40)+" < D_"+m+" < "+decimal(BigInt(d)+1n,40));
}
})(s=>console.log(s));
