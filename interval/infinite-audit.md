# Audit of infinite optimal sets on the Brownian interval

AI utilising a research process developed by Alistair David Bates Price. This is an internal mathematical and prior-art note.

## Necessity and the endpoint caveat

Let $C(z^2)=\int\cosh(zy)\,d\mu(y)$ and $H_m(z^2)=\cosh(Lz)-(1+mz^2)C(z^2)$. The bounded analytic function
$$e^{-Lz}H_m(z^2)/(1+z)^2,\qquad \Re z>0,$$
is nonzero as a function if the optimum set is exactly countable, since otherwise every positive rate minimizes. For an infinite list of distinct positive optimal rates $s_j$, analyticity at **zero** and at all finite points first excludes bounded accumulation. This step matters since the half-plane Blaschke condition by itself permits accumulation at zero. After reordering $s_j\to\infty$, that condition gives $\sum_j1/\sqrt{s_j}<\infty$.

## Exact sign construction

Let $a_j=\sqrt{s_j}$ and $b=1$ if zero is to minimize too, otherwise $b=0$. Take an even nonzero nonnegative smooth bump supported in $(-\delta/2,\delta/2)$ with bilateral Laplace transform $V(z)$, for $0<\delta<L$. Choose $J$ so $12\sum_{j\ge J}1/a_j<\delta/2$. Then
$$T(z)=z^{2(1+b)}V(z)\prod_j(1-z^2/a_j^2)^2\prod_{j\ge J}\left(\frac{\sinh(z/a_j)}{z/a_j}\right)^{12}$$
is the bilateral Laplace transform of an even real smooth function $h$ supported in $[-\delta,\delta]$. Truncate at a common upper index. Multiplication by a power of $z^2$ is even differentiation, and each hyperbolic factor is convolution with a uniform probability on $[-1/a_j,1/a_j]$. The Fourier transforms on $z=i\xi$ are dominated by the initial polynomial factors times the bump transform, integrable with every polynomial weight. Indeed $(1+x^2)^2|\sin x/x|^{12}\le1$. For $|x|\le\pi$ Euler's sine product gives $|\sin x/x|\le e^{-x^2/6}$, and outside use $1/|x|$. Exponent 24 also works. The products converge locally uniformly by $\sum a_j^{-2}<\infty$. Fourier inversion and dominated convergence give convergence of all derivatives. Common compact support identifies the limiting bilateral transform. All real nonzero arguments outside the prescribed list have strictly positive transform, since the convergent tails have no vanishing factor and summable deviations from one.

Subtract a small positive multiple of $h$ on $[0,L]$ from the normalized quasi-stationary density $\sqrt\alpha\cos(\sqrt\alpha y)$, where $\alpha=(\pi/(2L))^2$. The mass is unchanged since $T(0)=0$. Strict positivity on $[0,L)$ and strict concavity survive by compact support and smallness in $C^2$. The endpoint value at $L$ remains zero. The resulting $H_{1/\alpha}(z^2)$ is a positive multiple of $(1+z^2/\alpha)T(z)$. Dividing by $z^2C(z^2)$ gives precisely the desired zero-rate condition.

## Variation of the common level

Both sides of $m_0=1/\alpha$ are possible. Let $m$ be sufficiently close to $m_0$ but distinct, $\lambda=1/\sqrt m$. The value $T(i\sqrt\alpha)$ is nonzero: the bump cosine integral is positive and the compensating tail has no zero there by its support budget. Choose $U=T$ or $U=(1+2z^2/\alpha)T$ so that $c=\cos(\lambda L)/U(i\lambda)>0$. The latter multiplier changes the sign at $i\lambda$ without new positive zeros. Write $u$ for the corresponding inverse bilateral transform. In the second case $u=h+(2/\alpha)h''$. In either case $c\to0$ as $m\to m_0$.

Set $f_0(y)=\lambda\sin(\lambda(L-y))$ and solve
$$g+mg''=-2c u,\qquad g(L)=g'(L)=0.$$
Explicitly $g(y)=-2c\lambda\int_y^L\sin(\lambda(x-y))u(x)\,dx$. Then $g'(0)=c\lambda^2 U(i\lambda)=\lambda^2\cos(\lambda L)$, so $f=f_0+g$ has $f'(0)=0$. Integration by parts gives
$$(1+mz^2)\int_0^L f(y)\cosh(zy)\,dy=\cosh(Lz)-cU(z).$$
This proves unit mass and the prescribed exact gap. The correction is zero beyond $\delta$ and tends to zero in $C^2$, so positivity and strict concavity persist. Together with the unshifted construction this realizes an open interval of common levels.

## Obstruction for globally analytic densities

Suppose a smooth density near $L$ has infinitely many equal positive minima at level $m$. At $a_j\to\infty$,
$$2e^{-La_j}C(a_j^2)=\frac{1+e^{-2La_j}}{1+ma_j^2}.$$
Taylor expansion at $L$ with termwise Laplace integration gives the asymptotic coefficients $(-1)^k f^{(k)}(L)$ at $a_j^{-k-1}$. Equality along the sequence forces equality of all coefficients by subtracting earlier terms and scaling. Thus $f(L-x)$ agrees to every order with $\lambda\sin(\lambda x)$, $\lambda=1/\sqrt m$. If the density is analytic through $L$ and across the interval, analytic continuation, unit mass and nonnegativity force $\lambda L=\pi/2$. This is the quasi-stationary law, for which all rates minimize. A globally analytic density therefore cannot realize an exact countably infinite set.

## Prior-work checks

The analytic mechanism belongs to classical approximation theory. See [Almira, Müntz Type Theorems I](https://www.math.auckland.ac.nz/sat/papers/10/10.pdf), especially the approximation criterion and Lemma 9 on Blaschke products. [Luxemburg and Korevaar (1971)](https://doi.org/10.1090/S0002-9947-1971-0281929-0) construct entire functions with prescribed zeros and controlled real-axis growth by canonical products and a multiplier attributed to Wintner. Their §§2–5 are especially relevant. [Sedletskii (1993)](https://doi.org/10.1080/10652469308819008) addresses half-plane localization of transform zeros according to the abstract. The summability condition and the strategy of damping canonical products should not be claimed as new.

Targeted Exa searches combining Laplace zeros, Müntz, Blaschke, distributed resetting, countably many optimal rates and arbitrary optimal sets returned [Cao and Xiao](https://doi.org/10.5281/zenodo.25275331) on finite prescriptions on a tree and work on resetting distributions, e.g. [random reset positions](https://arxiv.org/abs/2401.01125) and [abrupt transitions](https://arxiv.org/abs/2507.14483). I did not find a match for the infinite Brownian prescription in these results. This is a bounded literature check, with no priority conclusion.
