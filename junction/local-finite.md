# A direct finite-layer counterexample

Run `python3 local_certificate.py` with assertions enabled. The code uses only the standard library and verifies derivative signs by outward-rounded rational intervals. The argument below gives an unbounded family independently of the optical inverse, Hermite interpolation, Brouwer's theorem and exact coexistence. It establishes a logarithmic lower bound. For the sharp order and exact local levels see `local-contrast.tex`.

## Physical design

Fix \(b=c=1/2\), a unit path and two reflecting lengths \(L\). For even \(n\ge2\) put
\[
 D=4n+8,\quad \rho=10^{-D},\quad K=10^{6D},\quad B=K/4,
 \quad L=10^{-2D},\quad z_0=\sqrt{B\rho}=\tfrac12\,10^{5D/2}.
\]
Then \(K L^3=1,\ z_0L=1/(2\sqrt \rho)\). Index \(i=0,\ldots,n-1\) and \(j=1,\ldots,n\). Set
\[
 x_i=\tfrac34-\frac{i}{2(n-1)},\quad p_i=-\log x_i,\quad s_i=(-1)^{i+1}.
\]
Thus \(p_i\) increase in \([1/4,2]\). With \(U_{n+1}=0\), solve by exact Lagrange interpolation for rational \(U_j\) satisfying
\[
 \sum_{j=1}^{n} j(U_j-U_{j+1})x_i^j=s_i.
\]
The density on the first \(n\) cells of width \(1/(2z_0)\) from the attachment of arm one is \(Bq_j^2\), where \(q_j=1+\rho U_j\). The rest of arm one and all of arm two have density \(B\). If \(P(X)\) of degree \(<n\) takes the values \(s_i/x_i\), then its coefficients are \(j(U_j-U_{j+1})\) in powers \(X^{j-1}\). Its coefficient sum in absolute value is bounded by
\[
 4(4(n-1))^{n-1}\sum_{i=0}^{n-1}\frac{1}{i!(n-1-i)!}
 \le4(8e)^{n-1}\le22^n,
\]
since each numerator factor \(X-x_i\) costs at most two and spacing is \(1/(2(n-1))\). Thus \(|U_j|\le22^n,\ 0.99\le q_j\le1.01\), and the arm densities lie in \([B/4,4B]\).

## Exact transfer and global uniqueness

Use \(r=\rho p^2\), \(p>0\). Let \(H_i=h_i/(z_0p)\) be the normalized input admittance. For \(S=\sinh(\sqrt r)/\sqrt r\), \(A=2(\cosh\sqrt r-1)/r\) and \(m=B/4\), the transfer formula specializes to
\[
 \frac{M}{m}=A(H_1H_2+2/B)+\frac{S}{pz_0}(4H_1+2H_2)
\]
since \(V=S/2,\ W=A/4,\ P_{\rm path}=A/2\).

Write \(\mu_i=\rho_i(0)\), with \(\rho_i=h_i/r\). For \(0<r\le r_0=1/(BL^2)\), convexity of the reflecting solution gives \(\mu_i-\rho_i\le rL\mu_i\rho_i\), hence \(\rho_i\ge BL/20\) since \(BL/4\le\mu_i\le4BL\). Using the initial path factors yields
\[
 M(r)-M(0)\ge r\rho_1\rho_2(1/4-L\mu_1/\rho_2-L\mu_2/(2\rho_1))>0
\]
by \(320L<1/4\). For \(r\ge r_0\), constant-density comparison gives \(M(r)\ge (B/16)\tanh^2(1/2)>B/256\), whereas \(M(0)\le1/2+6BL<B/256\). Zero is uniquely optimal.

## Derivative certificate

Let \(V=(H-1)/\rho\) on either side of a cell. For a homogeneous reflecting tail of length \(t/z_0\),
\[
 V=(\tanh(tp)-1)/\rho,\quad
 -2a_t/\rho\le V\le0,\quad
 0\le V'\le4t a_t/\rho,\quad a_t=12!(2/t)^{12},
\]
where primes denote \(p\)-derivatives. This uses \(e^{-2tp}\le a_t\) for \(p\ge1/4\). The parameter is \(t=z_0L-n/2\) on arm one and \(t=z_0 L\) on arm two.

For one cell write \(v\) for \(V\) at its far end. Abbreviate \(q=1+\rho u,\ u=U_j,\ E=\exp(-q p),\ Z=(u-v)E,\ D_*=q+1+\rho(v+Z)\). Direct transfer gives
\[
 H_{\rm near}=q\,\frac{q+H_{\rm far}-(q-H_{\rm far})E}{q+H_{\rm far}+(q-H_{\rm far})E},
 \qquad V_{\rm near}=u-\frac{2q Z}{D_*}.
\]
At \(p_i\) use \(x_i(1-4\rho |u|)\le E\le x_i(1+4\rho |u|)\) since \(|p_i\rho u|\le2\rho|u|\le1/2\) and \(|e^h-1|\le2|h|\) there. The derivatives use \(E'=-qE,\ Z'=(u-v)E'-v'E,\ D_*'=\rho(v'+Z')\). Thus
\[
 \frac{1}{m\rho}\frac{dM}{dp}
 =\frac{A'}{\rho}(H_1H_2+2/B)+A(V_1'H_2+V_2'H_1)
 +\frac{(S'/p-S/p^2)(4H_1+2H_2)+\rho(S/p)(4V_1'+2V_2')}{\rho z_0}.
\]
On \(1/4\le p\le2\), \(0<\rho\le1/100\), the positive series in \(\rho p^2\) give \(1\le S\le2,\ 0\le S'\le1,\ 1\le A\le1+4\rho,\ 0\le A'/\rho\le1/2\). Sum geometric majorants with \(2k/(2k+1)!\le1/3\) and \(4k/(2k+2)!\le1/6\), \(k\ge1\).

The software applies exactly these bounds with fixed-denominator integer intervals rounded outwards at every operation. The scale is \(10^{2D+16}\). It verifies at every point that \(s_i(dM/dp)/(m\rho)>49/100\). No floating-point root or derivative is used. The checked \(n=2,4,8,16,24,32\) include 16 disjoint local minima at \(K=10^{816}, L=10^{-272}\). These large parameters test the mechanism and carry no practical or lowest-cost claim. Each gap with signs \(-,+\) contains an interior local minimum, strict by real analyticity. Since \(r(p)\) is strictly increasing, these signs hold in the original variable as well. The local levels need not coincide.

## Quantitative uniform version

Use \(J=22^n,\lambda=\rho J\). For every \(n\ge 2\),
\[
 \rho\le10^{-16},\qquad \lambda\le 4.84\cdot10^{-14},\qquad
 \rho J^2=10^{-8}(484/10000)^n<3\cdot10^{-11}.
\]
In this section \(v=(H-1)/\lambda\) and \(u=U_j/J\) are normalized, so \(|u|\le1\).
Both homogeneous tails have \(1/(4\sqrt\rho)\le t\le 1/(2\sqrt\rho)\), since \(2n\le10^{2n+4}\). On the full interval \(\log(4/3)\le p\le\log 4\) their \(a_t=12!(2/t)^{12}\) is bounded by \(4\cdot 10^{19}\rho^6\). Both \(2a_t\) and \(4t a_t\) are at most \(8\cdot10^{19}\rho^{11/2}\le\rho^2\le\lambda^2\). Thus both \(|v|\) and \(|v'|\) are at most \(\lambda\) before any cell.

Put \(a=u-v,\ q=1+\lambda u,\ E=e^{-qp}\), and \(D_*=2+\lambda(u+v+aE)\).
Using \(2q-D_*=\lambda a(1-E)\), the exact update simplifies to
\[
 T=u-Ea-\lambda R,\qquad R=\frac{a^2E(1-E)}{D_*}.
\]
For \(|v|\le 2\) one has \(D_*>1,\ |a|\le 3\). Also \(0<E\le1,\ |E-x|\le4\lambda,\ |E'|=qE<1,\ |E'+x|\le5\lambda\), using \(x\le3/4\) and \(p\le 2\). Hence
\[
 |T-((1-x)u+xv)|\le21\lambda,\quad |T|\le7/4+21\lambda<2.
\]
Since \(|D_*'|\le\lambda(|v'|+3)\), differentiating \(R\) gives
\[
 |R'|\le 6|v'|+9+9\lambda(|v'|+3)\le7|v'|+10,\qquad
 |T'-x(v'+a)|\le\lambda(11|v'|+25).
\]
It follows inductively that \(|v'|\le12\), since \(3(12+3)/4+157\lambda<12\). Comparing with the linear recursion \(w_{\rm new}=(1-x)u+xw\) started from zero, the errors \(e=|v-w|\), \(g=|v'-w'|\) satisfy
\[
 e_{\rm new}\le 3e/4+21\lambda,\qquad
 g_{\rm new}\le 3(g+e)/4+157\lambda.
\]
Thus \(e\le84\lambda,\ g\le880\lambda\) throughout. Returning to \(V=Jv\), at a test point
\[
 |V_1'-s_i|\le 880\rho J^2,\qquad |V_2'|\le \rho J^2,\qquad
 |H_i-1|\le2\lambda .
\]

The positive series for \(A\) gives \(A'/\rho\le p/[6(1-\rho p^2)]\le25/72\) using only \(\rho\le1/100,\ p\le2\). The first term in the reported scaled derivative is consequently below \(0.35\) using the actual bounds on \(\lambda,B\). For the second,
\[
 |A(V_1'H_2+V_2'H_1)-s_i|
 \le4\cdot881\rho J^2+4\lambda+4\rho<10^{-6}.
\]
Finally \(S/p\le8,\ |S'/p-S/p^2|\le36,\ |V_i'|,|H_i|\le2\) at these points. The last fraction in the derivative is bounded by \((432+96\rho)/(\rho z_0)\le866\rho^{3/2}<10^{-18}\). Combining the three estimates gives
\[
 \boxed{\displaystyle s_i\,\frac{dM/dp}{m\rho}>0.64}
\]
at every interpolation point for every even \(n\ge2\). Continuity on the closed gaps with endpoint derivative signs \(-,+\) produces an interior minimum, strict by real analyticity and nonconstancy. The rate change \(r=\rho p^2\) is strictly increasing throughout the sampled interval. The gaps are disjoint, and the global argument excludes every such minimum from being global.
