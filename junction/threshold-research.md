# Sharp universal length threshold on a Y tree

AI utilising a research process developed by Alistair David Bates Price. Internal analytic result for review. Uses the definitions in `junction.tex`. Priority unconfirmed.

## Result

The sharp universal sufficient constant in a guarantee $KL^2\le C$ for uniqueness of the global optimum is **$C=2/9$**. This constant is sharp also for uniqueness of the local minimum and for having at most one stationary rate. In fact for each fixed $0<b<1$, $c=1-b$ put
$$
 w_*=(b^2+c^2)/6,\qquad C_b^*=8w_*/3=4(b^2+c^2)/9.
$$

* If $K\ell_i^2\le C_b^*$ on either arm there is a unique global minimum and at most one stationary rate, with strictly positive second derivative there.
* Fix any $s>0$ with $s^2>C_b^*$, either choice of the shorter arm, and **any fixed positive length of the other arm**. Every sufficiently large $K$ admits an example with the shorter length $s/\sqrt K$ and precisely two global minima, at zero with strictly positive derivative and at a positive rate with strictly positive second derivative. The path density is one. Each reflecting arm has just one band of speed density $K$ in a unit background. Smooth versions exist too.
* Minimize over $b$ by taking $b=c=1/2$ for the absolute constant. At $b=0$ there is no restriction needed, by the square identity with $B=S$ since $W=0$ and $V=S$.

This is a threshold for a guarantee from the product alone. Exceeding it does not force coexistence for every fixed $(K,L)$ or every speed choice. This result includes zero in the coexisting pair. Exact thresholds for two strictly positive global minima or separately for every finite contrast remain open here.

## Refinement of the upper bound

The proof in `short.tex` works with $1/12$ replaced everywhere by $w_*$ and $12$ by $1/w_*$. Indeed $S'(0)/S(0)\ge1/6$, $V'(0)/V(0)\ge b^2/2+c^2/6$ and $W'(0)/W(0)\ge w_*$. The first two lower bounds exceed $w_*$ by $bc/3$ and $b^2/3$, respectively. Thus $p=-\rho_i'(0)/\rho_i(0)\le w_*$ suffices.

For finite $K>1$ and fixed mass $m$ on an arm of length $\ell$, the maximal tail at each $t$ is $\min(m-t,K(\ell-t))$, simultaneously attained by speed one then $K$. Squaring and integrating yields the improved sufficient test
$$
 \max_{\ell\le m\le K\ell}
 \frac{m^3-K^2(m-\ell)^3/(K-1)^2}{3m}\le w_* .
$$
At $K=1$ take $\ell^2/3$. The simpler $3K\ell^2/8$ bound of `short.tex` is saturated asymptotically by concentrating high density on the last three quarters of the arm.

## Sharpness through an explicit singular limit

The long arm begins with a light stretch before a heavy band. Its admittance is almost constant on compact positive rate intervals. This leaves as limiting positive-rate profile the product of the path transfer $W$ and the normalized short-arm transform. The sign of the slope of that profile at zero changes exactly at the proposed threshold.

On the unit-density path put
$$
 W_0(r)=\frac{\sinh(b\sqrt r)}{b\sqrt r}\frac{\sinh(c\sqrt r)}{c\sqrt r},
 \qquad X_1=S,\quad X_2=V/c.
$$
Then $W=bcW_0$, $W_0'(0)=w_*$ and $W_0(0)=X_1(0)=X_2(0)=1$. Define $u_1=\rho_1$, $u_2=c\rho_2$, writing $u,v$ for the short and long transforms in this scaling. Let $X$ be the path factor of the short arm, $Y$ the other. Then
$$
 M=P+Xu+Yv+b r W_0uv .
$$
Choose $0<\sigma<s$ so
$$
 w_*<p_*:=3\sigma^2/8<\min(X_1'(0),X_2'(0)).
$$
This is possible by the two strict inequalities above.

Write $N=K^{1/8}$ real, tending to infinity. On the short arm of length $s/N^4$, take speed $K=N^8$ on $\sigma/(4N^4)<x<\sigma/N^4$ and one elsewhere. Write $m=u(0)\asymp N^4$, $\phi_N=u/m$. In the coordinate $N^4x$ the scaled speed is one on the band and $N^{-8}$ off it. Thus on bounded rate intervals with all fixed-order derivatives
$$
 \phi_N\longrightarrow \phi(r)=
 \frac{\tanh(l\sqrt r)}{l\sqrt r\,[1+a\sqrt r\tanh(l\sqrt r)]},
 \qquad a=\sigma/4,\quad l=3\sigma/4.
$$
Indeed the limiting tail has zero admittance, the band input admittance is $\sqrt r\tanh(l\sqrt r)$, and a zero-density gap of length $a$ maps $h$ to $h/(1+ah)$. Convergence follows by multiplying the three constant-coefficient transfer matrices, with removable divisions at zero by analyticity. Hence $p_N=-\phi_N'(0)\to l^2/3+al=p_*$. The term $P+Xu$ is strictly increasing for large $N$ by the slope argument in `short.tex` with $1/X'(0)$ replacing $12$.

The function $G=W_0\phi$ has $G(0)=1$, $G'(0)=w_*-p_*<0$ and tends to infinity since $\phi\ge1/(1+p_*r)$ by Jensen applied to the Stieltjes mixture. It has a unique nondegenerate minimum at $r_*>0$ with $g=G(r_*)\in(0,1)$. Indeed apply the square identity in `short.tex` with $A=B=W_0$ and $u=\phi_N$, then pass to the limit. The strictly positive term involving $W_0''$ persists. Fix a closed interval $I=[\theta_-,\theta_+]\subset(0,1)$ with $g$ strictly in its interior.

On the long arm of any fixed length $D>0$, put speed $K$ on a band of thickness $t=N^{-3}$ beginning at
$$
 y=\theta b m/n_0,\qquad n_0=D+(K-1)t,\qquad\theta\in I,
$$
and one elsewhere. Thus $n=v(0)$ is $n_0$ or $c n_0$, of order $N^5$. The band fits since $y\asymp N^{-1}$. If $q_N=-v'(0)/v(0)$ then
$$
 q_N=n_0 y+O(n_0t+1)=\theta b m+o(m)
$$
uniformly. In fact $q_N/n_0$ is the average of $\min(x,x')$ under independent draws from the normalized physical speed measure. Both draws lie in the band except for probability $O(1/n_0)$.

On compact subsets of $(0,\infty)$ the long-arm input admittance is asymptotic to $1/y$ in the following sense. The end tail has admittance $h_T=\sqrt r\tanh((D-y-t)\sqrt r)$. The band input is
$$
 h_B=k\frac{h_T+k\tanh(kt)}{k+h_T\tanh(kt)},\qquad k=N^4\sqrt r.
$$
Here $h_B/k\to1$ in $C^2$ uniformly since $kt=N\sqrt r$. The initial light gap has input
$$
 h_{\rm in}=\sqrt r\frac{h_B+\sqrt r\tanh(y\sqrt r)}
                            {\sqrt r+h_B\tanh(y\sqrt r)} .
$$
Since $yk\to\infty$ and $y\to0$, factoring $y\sqrt r$ from the hyperbolic tangent gives $y h_{\rm in}\to1$ in $C^2$. These estimates are uniform in $\theta$, and hold also with one parameter derivative by the displayed formulas. Thus $v/n=h_{\rm in}/(r n_0)$ gives
$$
 \frac{M(r)}n\longrightarrow G(r)/\theta\quad\text{in }C^2_{\rm loc}(0,\infty),\qquad
 \frac{M(0)}n\longrightarrow 1 .
$$

Exclude any competing boundary layer at zero or escaping optimizer at infinity. Choose $\delta>0$ small so $b m/(1+p_N\delta)>q_N$ uniformly over $I$ for large $N$. For $0<r\le\delta$ use $Y,W_0\ge1$ and Jensen on both arms:
$$
 \frac{(Y+b r W_0 u)v}{n}\ge
 \frac{1+b m r/(1+p_N\delta)}{1+q_N r}>1.
$$
Together with the increasing $P+Xu$ this gives $M(r)>M(0)$ and $M'(0)>0$. For $r\ge1$,
$$
 \frac{M(r)}n\ge
 \frac{b m r}{1+q_N r}\frac{W_0(r)}{1+p_N r}
 \ge C\frac{W_0(r)}{1+C' r}\to\infty
$$
uniformly with positive constants. On the intervening compact interval take a small closed interval about $r_*$ with $G''>0$ and strictly opposite derivative signs at its endpoints. The remaining compact set has a positive gap above $G(r_*)$. All these properties persist uniformly after scaling by $1/\theta$ and small $C^2$ perturbation. Thus there is exactly one candidate for a positive global optimum, near $r_*$ and nondegenerate.

At $\theta_-$ the positive candidate is above the endpoint value. At $\theta_+$ it is below. Continuity gives exact coexistence with only the two stated global optima. In fact the normalized difference at the candidate has parameter derivative tending uniformly to $-g/\theta^2$ by stationarity and the parameter estimates, so the crossing is unique in $I$.

For each sufficiently large fixed $K$, smooth the bands by convolving their indicators with a nonnegative unit-mass smooth kernel of tiny compact support. All band endpoints are strictly interior. The speed range and lengths are preserved. On each bounded rate interval the transfer matrices and two derivatives converge uniformly in $\theta$ as the smoothing radius tends to zero by the integral equation and its differentiated versions. Strict derivative at zero and compact positive gaps, the nondegenerate candidate and the opposite comparisons at the parameter endpoints persist. At arbitrarily large rates use $M\ge P$ and a uniform bound on $M(0)$ for fixed $K$. This proves the smooth assertion.

## Independent finite rational certificate

The script `threshold_certificate.py` certifies a specific $0<KL^2-2/9<10^{-12}$ by an alternative continuity argument using only jets at zero and a global lower bound. Its contrast is deliberately large. The preceding analytical proof gives the stronger statement for all sufficiently large $K$.

Use $b=c=1/2$, the short arm first, and write $M=A+B\rho_2$, $A=P+S\rho_1$, $B=c(S+b r W_0\rho_1)$ since $V=c S$. Put $m=\rho_1(0)$, $p=-\rho_1'(0)/m$, $n=\rho_2(0)$, $q=-\rho_2'(0)/n$. The band of excess mass $d=(K-1)t$ in the unit-length long arm starts at $y\in[0,m/n]$, with $n=d+1$. At $y=0$, $q\le nt+1/n$ by the squared-tail integral formula. The script checks $q<bm w_*/p$ there. Since $W_0\ge1+w_*r$, Jensen gives $B\rho_2>cn$ at all positive rates with positive derivative at zero. Also $A$ is increasing by $p<1/6$. At the other endpoint $q\ge d^2 y/n$ exceeds $q_*=1/6+bm+A'(0)/(cn)$, so $M'(0)<0$ there.

At the first $y$ with $M'(0)=0$, we have $q=q_*$. Directly,
$$
 M''(0)/2=A''(0)/2+q_* A'(0)
  +cn\{1/120+bm(w_*-p)+\mathrm{Var}(Z)\},
$$
where $Z(x)=\int\min(x,z)w_2(z)dz$ under the normalized long speed law. This variance equals $\rho_2''(0)/(2n)-q^2$ by the kernel formula. On the band $|Z-dy|\le d t+1$, and globally $|Z-dy|\le d(y+t)+1$. The latter is needed only for the background fraction $1/n$. Also $A''(0)/2\le 1/720+m(1/120+m Lp)$ since the short-arm kernel has operator norm at most $m L$. The rational script checks that these upper bounds give strictly negative curvature. Consequently a positive rate improves on zero already just before the first derivative crossing. Along this shortened parameter path $M'(0)$ is uniformly positive, small positive rates are excluded uniformly and $P$ excludes escape to infinity. Continuity of the minimum on the intervening compact interval gives coexistence with zero. The independent finite check does not certify uniqueness of the positive candidate.
