# A matching necessary gap for two equal minima

For fixed bounded admissible path density, $0<b<1$, fixed short scale $s>0$, put $\lambda=\sqrt K$, $\ell=s/\lambda$. Keep the short-arm density arbitrary in $[1,K]$ and set
\[
  a=W_0'(0),\qquad p=-\rho_{\rm short}'(0)/\rho_{\rm short}(0),
  \qquad h=p-a.
\]
If there are two distinct global minimizing rates, then **$h\ge c\lambda^{-1/4}$** for large $\lambda$. The constant can be uniform for $s$ in any fixed compact subset of $(0,\infty)$. No restriction on the long-arm length or shape is needed beyond the model assumptions. In particular no reduction to one long band is needed. This and the companion sufficient construction in shape-referee.md give a two-sided order $K^{-1/8}$ for the excess of the finite-contrast length guarantee above $8a/3$ at each fixed interior path and fixed long length.

## Reciprocal-response estimates on the other arm

Use the unscaled arm for this calculation. Let $\mathcal B$ have kernel $\min(x,y)$ on $L^2(w\,dx)$, $\rho=\langle1,(1+r\mathcal B)^{-1}1\rangle$, $Z=1/\rho$, $g=f/\rho$, $f=(1+r\mathcal B)^{-1}1$. Then
\[
 (1+r\mathcal B)g=Z1,\quad \int wg=1,\quad
 Z=\min_{\int w u=1}\langle u,(1+r\mathcal B)u\rangle.
\]
Strict convexity and the first identity prove the minimum formula. Differentiating at fixed arm gives $Z'=\langle g,\mathcal B g\rangle$, $I=Z-rZ'=\int wg^2$. The following estimates hold uniformly in the length and density:
\[
 I\ge\frac{\sqrt r}{2\lambda},\qquad
 -Z''\ge\frac{c_0}{K^2 I^3}.
\]

For the first, the admittance $-f'(x)/f(x)$ of the remaining piece of the arm is at most $\lambda\sqrt r$, by comparison with constant density $K$. Here primes on the spatial function denote differentiation in space. Since $-g'(0)=r$ and $g'(D)=0$,
\[
 r^2/2=\int r w g(-g')\le r\lambda\sqrt r\,I .
\]
At zero the bound is automatic. Also $I$ is nondecreasing since $I'=-rZ''$.

For the curvature test take any real $z$ with $\int w z=0$. Differentiating the constrained equation in the rate gives
\[
 -Z''/2=\langle\dot g,(1+r\mathcal B)\dot g\rangle
 \ge\frac{\langle z,\mathcal B g\rangle^2}{\langle z,(1+r\mathcal B)z\rangle}
\]
by Cauchy–Schwarz in the energy inner product. Choose the four interior fifth-quantiles $x_1,\ldots,x_4$ of the probability $wg\,dx$ and put
\[
 z=g(\mathbf1_{[x_1,x_2]}-\mathbf1_{[x_3,x_4]}).
\]
The function $g$ is nonincreasing, so $g(x_1)\le5I$ since $I$ is its average under that probability. On $[x_1,x_4]$, $(\mathcal B g)'=\int_x^D wg\ge1/5$, and $-g'=r(\mathcal B g)'$. Consequently $r(x_4-x_1)\le25 I$. Also $x_3-x_2\ge1/(25 K I)$ because the intervening mass is $1/5$ and the density there is bounded by $5KI$. The two equal masses in $z$ give
\[
 |\langle z,\mathcal B g\rangle|\ge(x_3-x_2)/25\ge1/(625 K I).
\]
The first term in the denominator is at most $I$. For the second, $\int_x^D wz$ vanishes outside the quantile span and has modulus at most $1/5$, so $r\langle z,\mathcal B z\rangle\le r(x_4-x_1)/25\le I$. We may therefore take $c_0=625^{-2}$. This test also proves strict concavity at rate zero. Replacing $\rho$ by $c\rho$ just changes constants by a fixed factor.

## Check of the equivalent dual tent proof

The alternative proof from the parent agent works. Put $q(x)=\int_x^D wg$ so that $q'=-wg$ and $(q'/w)'=r q$. In particular $q(0)=1$, $q(D)=0$ and $q=-g'/r$ only for $r>0$. Defining it by the tail avoids the apparent singularity at zero. At jumps $q'/w$ is continuous. Integrating by parts verifies
\[
 Z=-q'(0)/w(0)=\min_{v(0)=1,v(D)=0}\int_0^D(v'^2/w+r v^2)\,dx,\qquad
 I=\int q'^2/w .
\]
Use the one-sided flux at zero in this display. The constrained quadratic derivative formula above gives $-Z''/2\ge(\int q H)^2/\int(H'^2/w+rH^2)$ for endpoint-zero tests $H$. In the coordinate $u=\int_0^x w$, the energy of the derivative is $\int q_u^2du=I$, so the interval $[0,1/(4I)]$ lies inside the arm (indeed $1\le I\int w$), and $q\ge1/2$ there. A triangular tent of height one has energy $16I$, and $L=\int H\,dx\ge1/(8KI)$. Its contribution gives
\[
  -Z''/2\ge \frac{L^2}{4(16I+r L)}
  \ge \frac{c}{K^2 I^3+rKI}.
\]
The middle expression is increasing in $L$ and $r\le4KI^2$ gives the claimed form. This is a shorter alternative to the quantile test. One can close the tent proof entirely within this coordinate system. Since $\int g^2\,du=I$ and $g$ decreases, $g(1/(8I))\le\sqrt8 I$ in the $u$ coordinate. On $1/(8I)\le u\le1/(4I)$ the drop of $g$ is at least $r/(16KI)$ by $-dg/dx=rq$, $q\ge1/2$, $dx/du\ge1/K$. Thus $r\le16\sqrt8 K I^2$ without the remaining-piece comparison. This weaker numerical constant suffices for every step below.

## Contact comparison and localization

Use the scaled short response $u=m\phi$ and scaled long response $v$ as in threshold.tex, so $m\asymp\lambda$ whenever $p>a$. In fact $p\le\ell\rho_{\rm short}(0)$ and $\rho_{\rm short}(0)\le K\ell$. Put $G=W_0\phi$ and write
\[
 M=A+Bv,\qquad A=P+mX\phi,\qquad B=Y+bmr G .
\]
Use $Z=1/v$, $I=Z-rZ'$ henceforth. The two reciprocal estimates continue to hold with possibly different positive constants.

By the uniqueness theorem it suffices to consider $0<h$ smaller than any sufficiently small fixed constant. Let $r_-<R$ be two global minimizing rates at level $L$. Both lie in $[0,384]$ by the manuscript's large-rate bound. On this compact interval $\phi$ has uniformly bounded derivatives through order two and is uniformly positive since $\|\mathcal B_{\rm short}\|\le s^2$ and $\phi\ge1/(1+pr)$. The following bounds are uniform for small $h$:
\[
 A\asymp m,\quad A'\gtrsim m,\quad |A''|\lesssim m,\qquad
 B\asymp1+mr,\quad B'\gtrsim m,\quad
 B''\ge m(c_1 r-C_1 h).
\]
For $A'$ use $X'(0)>a$ and $\phi'/\phi\ge-p/(1+pr)$ from the slope inequality. Then $X'(1+pr)-pX$ has derivative $(1+pr)X''\ge0$ and positive initial margin. For $B'$ use $(r\phi)'\ge(1+rs^2)^{-2}$ from the mixture. For $B''$ first use
\[
 (W_0^2 G')'\ge W_0^2 W_0''\phi\gtrsim1,\qquad G'(0)=-h .
\]
It follows that $G'\ge c_2r-C_2h$ on the compact interval. Further
\[
 (rG)''\ge rW_0''\phi+2(1+r\phi'/\phi)G',
\]
by expanding and using $\phi\phi''\ge2(\phi')^2$. The multiplier of $G'$ is between zero and two. Strict positivity of $W_0''\phi$ proves the bound.

We also need
\[
                 2 B'A'+B A''\ge0
\]
on this interval, with lower bound $c_3 m^2$ on a fixed neighborhood of zero. Near zero this follows immediately from $B',A'\gtrsim m$, $B\lesssim1+mr$, $|A''|\lesssim m$, first shrinking the neighborhood and then increasing $\lambda$. Elsewhere $G'\ge0$ for small $h$. The ratio $Y/W_0$ is nondecreasing by the path energy argument, and $B/W_0=Y/W_0+bmr\phi$ is nondecreasing. Hence $B'/B\ge W_0'/W_0$. The product identity in short.tex applied to $X\phi$ with multiplier $W_0$ gives $(X\phi)''+2(W_0'/W_0)(X\phi)'\ge0$ since both $(X\phi)'$ and $G'$ are nonnegative. Adding the $P$ term proves the claim.

On $[0,R]$, $L-A>0$ since $A$ increases and $L-A(R)=B(R)v(R)>0$. Define
\[
 J=B/(L-A),\qquad F=J-Z\ge0 .
\]
The sign follows by clearing denominators in $M-L$. We have $F(r_-)=F(R)=0$, $F'(R)=0$ and $F'(r_-)\ge0$ even for an endpoint contact. Somewhere between the contacts $F''\le0$, hence $J''<0$ there. Explicitly
\[
 J''=\frac{B''}{L-A}+
       \frac{2B'A'+BA''}{(L-A)^2}+
       \frac{2B(A')^2}{(L-A)^3}.
\]
Thus a negative point must lie at $r\lesssim h$. In this range the middle term has numerator $\gtrsim m^2$. Negativity forces $L-A\gtrsim m/h$. It follows that $y=m/L\lesssim h$ and $L-A\asymp L$ uniformly on $[0,R]$ since $A=O(m)$. Therefore
\[
 J(0)\lesssim y/m,\qquad
 F''\ge J''\ge y(c_4 r-C_4h).
\]
Integrate from $r_-$ to $R$, using $F'(R)-F'(r_-)\le0$, to obtain $R+r_-\lesssim h$. This argument needs neither a zero-rate minimizer nor stationarity at the left endpoint.

## Early competitors and the two scales

For $0\le s'\le R$, concavity of $Z$ and $F'(R)=0$ imply
\[
 \frac{c\sqrt{s'}}{\lambda}\le I(s')
   \le J(s')-s'J'(R)
   \le C y(1/m+h^2s') .
\]
For the last inequality integrate $J'(t)-J'(R)\le C y hR$ from zero to $s'$, using the lower bound on $J''$. Take $s'=Ah^2$ for a sufficiently large absolute-in-the-fixed-data constant $A$ if $R\ge Ah^2$. Since $m\asymp\lambda$ and $y\lesssim h$, this yields
\[
 c\sqrt A\le C_5+C_6 A\lambda h^4,
\]
which implies $\lambda h^4\gtrsim1$ by fixing $A$ large enough.

If $R<Ah^2$, suppose $\lambda h^4\le1$, as otherwise we are done. Then $I(r)\lesssim_A y/\lambda$ for every $r\le R$. At a point with $F''\le0$ the reciprocal curvature estimate gives
\[
 C y h\ \ge -Z''\ \gtrsim_A\
 \frac{1}{\lambda^4(y/\lambda)^3}
 =\frac{1}{\lambda y^3}.
\]
Thus $\lambda h^5\gtrsim_A1$ since $y\lesssim h$. This is already stronger than required for $h\le1$ and is incompatible with $\lambda h^4\le1$ as $h\to0$. Either way the required lower bound follows.

## Scope

The obstruction uses a common global level. It does not apply unchanged to distinct local minima with different values. The short profile is arbitrary and even the long-arm mass is unrestricted. The only use of a fixed-path assumption is in the uniform positive margins and compact derivative bounds. If $b$ tends to zero the constants need not remain bounded. Combining with the sufficient proof yields matching order, not the leading constant. This review is mathematical and makes no claim of priority or complete formal verification.
