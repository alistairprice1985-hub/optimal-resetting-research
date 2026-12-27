# Referee check of finite atomic resetting on a reflected interval

AI utilising a research process developed by Alistair David Bates Price. Internal mathematical audit. This report addresses validity and possible extensions. It does not establish priority.

## Conclusion

I found no counterexample to the spectral prescription for finite $m>0$ when the prescribed list contains zero and has size $d\ge2$. Count zero **in** $d$, use the same fresh distribution for the first and all subsequent attempts, and count multiplicities. An atom at the absorbing point $L$ must be admitted temporarily in the compact moment problem and excluded from the resulting law. For the claim about $k$ positive minimizers, the list obtained by taking the $k$ positive rates twice and zero once has odd size $2k+1$. If zero is to minimize too, take zero twice, giving even size $2k+2$.

I obtain uniqueness of the law **and the level** for the even prescription among laws with the indicated minimal index, and uniqueness of the law for a fixed level on either branch. I have no proof here that the odd prescription has a unique level.

## Transform, including the endpoint

Write $A=\partial_{yy}$, $K_s(y)=\sum_{j\ge0}s^j y^{2j}/(2j)!$, $\alpha=(\pi/(2L))^2$ and $C(s)=\int K_s\,d\mu$. Then $K_s$ is strictly positive on the closed interval for $s>-\alpha$. For $s>0$ the uninterrupted hitting-time transform is $C(s)/K_s(L)$. The renewal formula implies
$$M(s)-m=H_m(s)/(s C(s)),\qquad H_m(s)=K_s(L)-(1+ms)C(s).$$
The removable endpoint gives $M(0)=(L^2-\int y^2\,d\mu)/2$. Every probability law has $H_m(0)=0$. A double zero of $H_m$ at zero gives a simple zero of $M-m$ there. This is legitimate for a one-sided minimum. The formulas also allow initial mass at $L$, since a zero-duration success is valid.

## Spectral jets and endpoint Rolle counting

The auxiliary span is extended Chebyshev even for mixed real spectral nodes in $(-\alpha,\infty)$. Take the complete jets of orders $0$ through $j-1$ at each multiplicity-$j$ node. On that span $A$ acts on the jets by $A K_s^{[i]}=sK_s^{[i]}+iK_s^{[i-1]}$, with brackets denoting spectral differentiation. Removing one copy of a node $s_0$ by $A-s_0$ maps onto the smaller jet span by the Jordan chain formula. The kernel on even functions consists of multiples of $K_{s_0}$. This proves dimension by induction. The Wronskian identity
$$(A-s_0)f=K_{s_0}^{-1}\partial_y\big(K_{s_0}^2\partial_y(f/K_{s_0})\big)$$
loses at most one zero counted in $u=y^2$. To see the endpoint issue explicitly, let $h=f/K_{s_0}$ have $q$ zeros in $u$. Then $h_u$ has at least $q-1$. In $y$, the function $yK_{s_0}^2 h_u$ has a zero at $0$. A zero of order $b$ of $h_u$ in $u$ there yields order $2b+1$ in $y$, so after differentiation it still contributes $b$ zeros in $u$. At positive roots Rolle gives the order minus one plus one zero in each gap, including the first gap from the reflector. This accounts for at least $q-1$ zeros in $u$ in total. The case $h$ constant needs to be separated. This proves the required zero bound and independence of Hermite conditions.

## Moment boundary and escape

Let $E$ denote that $d$-dimensional span. The functional $v_m(f)=[(I+mA)^{-1} f](L)$ has $v_m(1)=1$ since zero is included. Its matrix inverse has no pole for $m>0$ with nonnegative nodes. The moment body is the convex hull of point evaluations on $[0,L]$, compact and full dimensional within the mass-one hyperplane. At $m_0=1/\alpha$, integrating by parts against the normalized density proportional to $\cos(\sqrt\alpha y)$ shows $v_{m_0}$ is the quasi-stationary law restricted to $E$. The density is positive throughout $[0,L)$, so this functional is in the relative interior.

* For odd $d\ge3$, prescribe a double zero at $L$ and $(d-3)/2$ interior double zeros. The $d-1$ conditions give a nonzero $f\in E$ of constant sign, orientable nonnegative, with $f''(L)>0$. Then $v_m(f)=-mf''(L)+O(m^2)$ is negative for small positive $m$. The path therefore reaches the boundary at a strictly positive $m<m_0$.
* For even $d$, increase $m$. With a positive node $s$, $v_m(K_s)=K_s(L)/(1+ms)$ eventually falls below $1$. With only zero jets, $v_m(y^2)=L^2-2m$ becomes negative. Thus a finite boundary point exists above $m_0$.

A nonzero supporting $f\ge0$ at the boundary must vanish on the support of every representing law. The zero-count bound implies finite support of index $I=2n_{\rm int}+n_{\rm end}\le d-1$. The prescribed jet equations hold by $v_m((I+mA)f)=f(L)$. Conversely those equations determine the moment functional, since $I+mA$ is invertible.

## Zero count and signs

If $H_m$ had $I+2$ zeros on $(-\alpha,\infty)$, take a sublist including all lower derivative orders at each chosen node. In its jet span impose double zeros at the interior support points, a simple zero in $u$ at the reflector if occupied, and a zero at $L$ of order one if unoccupied and two otherwise. These are exactly $I+1$ conditions. The resulting nonzero function has precisely the indicated multiplicities, and is orientable nonnegative. Its second derivative in $y$ is strictly positive at every occupied point, since $f''(0)=2 f_u(0)$ at the reflector. The equation $f(L)=\int(f+mf'')\,d\mu$ is then impossible. This argument also rules out identical vanishing.

Thus $d=I+1$ and no additional zero is possible. The sole law $\delta_L$ cannot solve the prescribed equations for $d\ge2$ because $H_m=-msK_s(L)$ then has only one zero. Hence $C(-\alpha)>0$ and the sign of $H_m(-\alpha)$ is the sign of $m\alpha-1$. For a finite law with no mass at $L$, the term $K_s(L)$ dominates exponentially as $s\to+\infty$. With mass at $L$ the sign is eventually negative. Crossing exactly $d$ zeros with multiplicity forces a positive eventual sign on the chosen branch in both parities. Thus $L$ is absent. Parity determines the reflector and interior count. The sign on all positive intervals follows, so the minimizer prescriptions are global.

For laws supported away from $L$, $d$ prescribed zeros require at least $\lceil(d-1)/2\rceil$ atoms by $d\le I+1$. In the even case the construction uses the minimum number, but the count alone does not force every law attaining that number to occupy zero. With $d/2$ interior atoms the index is $d$, which is one above the saturated boundary index. For the special global-minimum prescription including zero one must distinguish minimum atom count from minimum index.

## Uniqueness and extension

For a fixed $m$, any law of index $I=d-1$ gives a boundary point by imposing the corresponding $d-1$ vanishing conditions (double at interior support, simple at occupied ends). Every representing law must then be supported on the same finite set. The evaluation vectors of at most $d$ distinct points are linearly independent by the Chebyshev property, so that law is unique.

On the upper branch let $m_0<m_1<m_2$ with $v_{m_2}$ feasible. For nonzero $f\ge0$ in $E$ write $g=(I+m_1A)^{-1}f$. The algebraic identity
$$v_{m_1}(f)=\frac{m_2}{m_1}v_{m_2}(f)+(1-m_2/m_1)v_{m_2}(g)$$
holds. If $v_{m_1}$ is on the boundary, choose a supporting $f$ so that $g(L)=0$. Then $g'(0)=0$ and $g+m_1g''=f$. Divide by $h=\cos(y/\sqrt{m_1})>0$. The identity $(h^2(g/h)')'=hf/m_1$ shows $g<0$ on $[0,L)$ because $f$ is nonzero analytic. Therefore $v_{m_2}(g)<0$ and the displayed identity gives a contradiction. This proves that at most one boundary point on the upper branch is feasible. The lower branch has no such maximum principle. A first exit by itself proves no uniqueness there.

The proof remains valid for prescribed lists with negative nodes in $(-\alpha,0)$ if zero is still included. On the upper branch stop before the first pole $m=-1/s_{\min}$, at which $v_m(K_{s_{\min}})$ tends to infinity from below the pole and violates the bound $K_{s_{\min}}\le1$. No law can occur at or beyond that pole since the zeroth moment equation for this node would have a nonpositive left side and a positive right side. On the lower branch there is no pole. This extension concerns zeros of the analytic continuation, not negative physical restart rates.

## Atom-minimal laws can fail uniqueness

For an even prescription $d=2h$, let $m_*$ be the upper boundary level, with $h$ atoms including the reflector. Regard positions as coordinates $u=y^2$ and permit signed $u$ locally by analytic continuation. The moment map from the $h$ weights and $h$ positions to $E^*$ has invertible Jacobian there. Its columns are value and first derivative at each node, scaled in derivative columns by strictly positive weights. Confluent independence follows from the Chebyshev zero count, with the two conditions at $u=0$ counted in $u$. The constant moment enforces normalization automatically.

The implicit function theorem now realizes $v_m$ for $m$ near $m_*$ by a smooth list of weights and positions. Let $f$ be the nonnegative supporting function with a simple zero at the reflector and double zeros at the other nodes. In reflector coordinate $u$, its initial slope is strictly positive. Differentiating the representation against $f$ gives
$$v'_{m_*}(f)=w_0 f_u(0)u_0'(m_*).$$
With $g=(I+m_* A)^{-1}f$ the derivative also equals $v_{m_*}(g)/m_*<0$ by the previous section. For $m$ just below $m_*$ the reflector atom therefore moves strictly into the interval, all weights remain positive, and the other nodes stay interior. The index rises to $d$, allowing at most $d+1$ zeros. But $m>1/\alpha$ and the absence of mass at $L$ force equal positive signs on the two ends of the spectral interval. The total multiplicity must be even and is therefore exactly $d$. In particular the even prescriptions of global minima admit infinitely many distinct atom-minimal laws if occupying the reflector is optional. The level changes with the law.

## Derivative count by interlacing

The proposed derivative argument works without a strict sign orientation convention for the kernel determinants. Suppose $(p K_s')'=s w K_s$ with positive regular coefficients, $K_s(0)=1$ and $K_s'(0)=0$. Below, primes in a Wronskian mean spectral derivatives. By two integrations,
$$K_s(L)-K_s(y)=s\int_0^L w(x)K_s(x)\int_{\max(x,y)}^L p(t)^{-1}dt\,dx.$$
Average over $y$ to define the positive measure $\nu$ in $x$. Its density is positive for $x<L$ whenever $\mu\ne\delta_L$. Thus $M=\int K_s d\nu/\int K_s d\mu$ extends across zero. Split at the $n$ interior atoms. The $n+1$ interval transforms for $\nu$ interlace the singleton transforms of $\mu$, including occupied endpoints. This yields $q=I+1$ ordered nonzero transforms $T_i$.

Let $T=\sum T_i$ and $S_j=(T_{j+1}+\dots+T_q)/T$, $1\le j<q$. For selected ordered cuts $j_1<\dots<j_b$ let $B_0,\ldots,B_b$ be the transforms of the successive nonempty blocks of pieces. Successive column subtractions and the Wronskian quotient rule give
$$W(S_{j_1}',\ldots,S_{j_b}')=W(1,S_{j_1},\ldots,S_{j_b})
=T^{-(b+1)}W(B_0,\ldots,B_b).$$
The last determinant integrates the evaluation determinant of $K_s,\partial_s K_s,\dots,\partial_s^b K_s$ at strictly ordered positions, up to null endpoint coincidences. Distinct-point independence makes the integrand nonzero and continuity fixes its sign on the ordered simplex. The nonvanishing leading Wronskians imply that the derivatives form an extended Chebyshev system. For general coefficients it suffices to prove distinct-point independence by ordinary Rolle in the positive coordinate, using even the single Neumann derivative at zero as the extra stationary point. Analyticity of the spectral kernels in the parameter justifies differentiation of finite integrals.

Write $a_i$ for the indicator of a $\nu$ piece. Then $M/(1+M)=a_1+\sum_j(a_{j+1}-a_j)S_j$. All differences are nonzero by alternating order, so the derivative is nontrivial and has at most $q-2=I-1$ zeros with multiplicity, including rate zero. Since $M>0$, this counts the zeros of $M'$ as well. The usual separation by interior maxima gives $2k+z\le I$ for $k$ positive local minima and the indicator $z$ of a minimum at zero. The prescribed global-minimum examples attain this bound. Exclude $\delta_L$, for which $M$ vanishes identically.
