# Adversarial review of the short-arm threshold

I find no fatal error in the original three files. The proposed strengthening works for any fixed admissible path with an interior junction. In fact a **uniform finite-contrast sufficient condition for coexistence** is available. The short-arm family need not converge after rescaling.

Fix $b,c>0$, $b+c=1$, a bounded piecewise continuous path density $w\ge1$, and fixed $s,D>0$. Set $W_0=W/(bc)$, $a=W_0'(0)$. Choose either short arm, of length $s/\sqrt K$, with arbitrary admissible density, and let
\[
 p=-\rho_{\rm short}'(0)/\rho_{\rm short}(0).
\]
There exist $C,K_0$ depending on these fixed data such that, whenever $K\ge K_0$ and
\[
                  p-a\ge C K^{-1/8},
\]
a long arm of length $D$ with a single interior band at density $K$ on unit background gives exactly two global minima. Zero has strictly positive right derivative, and the positive one has strictly positive second derivative. The long-arm band can also be smoothed. For $p\le a$ the original uniqueness proof applies to every long arm. The interval $0<p-a<CK^{-1/8}$ is not resolved by this proof. No claim of an optimal exponent is made. The same argument works uniformly when $s$ ranges over a fixed compact interval of positive lengths.

## Path and scaling details

In local path coordinates $w_b,w_c$ write $X_1=S$, $X_2=V/c$. Expanding the Volterra solutions to first order gives
\[
 a=\int_0^b\frac{t(b-t)}b w_b(t)\,dt+
   \int_0^c\frac{t(c-t)}c w_c(t)\,dt.
\]
More explicitly
\[
 X_1'(0)-a=\frac cb\int_0^b t^2w_b(t)\,dt+
            \frac bc\int_0^c(c-t)^2w_c(t)\,dt,\qquad
 X_2'(0)-a=\frac1b\int_0^b (b-t)^2w_b(t)\,dt .
\]
Both differences are positive. Equivalently use monotonicity of $S/W_0,V/W_0$. Thus the initial logarithmic slope of $W$ is the smallest of the three arm multipliers. It need not be the smallest if one includes the separate term $P$. For example, at unit path density and $b=1/4$, $P'(0)/P(0)=1/12<a$. This distinction does not affect the proof.

For a fixed scaled shape $v$ on $[0,s]$, the formula $w_K(x)=K v(\sqrt K x)$ gives exactly
\[
 p_*=\frac{\int_0^s(\int_t^s v)^2\,dt}{\int_0^s v}.
\]
The literal density formula for every sufficiently large $K$ requires $0<\inf v\le\sup v\le1$ under the manuscript's admissibility conventions. An arbitrary bounded function need not qualify. In particular a shape vanishing on a gap is inadmissible as stated. For a nonzero piecewise continuous limiting profile $0\le v\le1$ use $1+(K-1)v(\sqrt K x)$ instead. The scaled profile converges in $L^1$ and $p\to p_*$. An arbitrary measurable limiting profile can also be approximated in $L^1$ by admissible ones. In each interpretation $p_*>a$ suffices. A fixed rough short density cannot at the same time be asserted smooth without allowing modification.

Keep the hypothesis $b>0$. At $b=0$, $W=0$ and the mixed forcing vanishes. Here even $p$ above the limiting path slope does not suffice. The two responses enter as $M=P+S(\rho_1+\rho_2)$, and $(S^2M')'>0$ by the same square inequality, independently of either length. The sharpness assertion at the boundary junction would be false.

## Quantitative proof

Write $N=K^{1/8}$ and $h=p-a>0$. Use $u_1=\rho_1$, $u_2=c\rho_2$, calling the short and long ones $u,v$, with corresponding path factors $X,Y$ from $X_1,X_2$. Put $m=u(0)$, $\phi=u/m$ and $G=W_0\phi$. The transfer is
\[
 M=P+Xu+(Y+brW_0u)v .
\]
Constants below are independent of the short density and the band parameter. The tail estimate gives $p\le3s^2/8$, so $h$ is bounded. Also $p\le\ell_{\rm short}\rho_{\rm short}(0)$ by bounding the tail by the full mass. Thus $m\asymp N^4$. The short min-kernel operator has norm at most $\ell_{\rm short}\rho_{\rm short}(0)\le s^2$, by Cauchy–Schwarz. The normalized spectral mixture therefore gives $|\phi^{(j)}|\le j!s^{2j}$ for nonnegative rates. We will only use $j\le2$. In particular the profiles have uniform bounds on every fixed compact interval, and $\phi\ge (1+pr)^{-1}$.

Choose a small fixed $d>0$ such that $r_0=dh\le1$, $\theta_+=1-dh^2/4\ge3/4$ and
\[
 G(r_0)\le 1-dh^2/2.
\]
This uses $G'(0)=-h$ and the uniform second derivative bound on $[0,1]$. Set $\delta=dh/8$. Fix a small constant $\theta_->0$ below $1/2$ and below one quarter of $\inf_{r\ge0}W_0(r)/(1+3s^2r/8)$, which is positive by growth of $W_0$. Use the original long-arm band of width $t=N^{-3}$, background length $D$ and location
\[
 y=\theta bm/n_0,\quad n_0=D+(K-1)t,\quad
 \theta_-\le\theta\le\theta_+ .
\]
It lies strictly inside the arm uniformly for large $N$. The normalized long mass $n=v(0)$ equals $n_0$ or $cn_0$, so $n\asymp N^5$, $y\asymp N^{-1}$. The exact minimum-kernel average gives
\[
 q=-v'(0)/n,\qquad q/(bm)=\theta+O(N^{-2})
\]
uniformly, since the error $O(n_0t+1)$ in $q$ is $O(N^2)$.

### No low or remote competitor

Jensen and $W_0\ge1+ar$ give the useful sharper inequality
\[
 G(r)\ge(1+ar)/(1+pr)\ge1-hr .
\]
For $0<r\le\delta$, $X,Y\ge1$ and $P\ge P(0)$ yield
\[
 M(r)-M(0)\ge
 r\left[-mp+\frac{n[bm(1-h\delta)-q]}{1+q\delta}\right].
\]
If $Nh$ exceeds a sufficiently large constant, the square bracket in the numerator is at least $bm\,dh^2/16$. The positive term beats $mp$ uniformly since
\[
 \frac{n h^2}{1+q\delta}\ \gtrsim\
 \frac{N^5 h^2}{1+N^4 h}\ \gtrsim\ Nh .
\]
This proves strict exclusion and $M'(0)>0$. In particular the sign of $(Xu)'$ need never be positive. For a fixed excess, the simpler comparison using $(1+p\delta)^{-1}$ from the proposed strengthening also works.

For $r\ge1$, Jensen gives $M/n\ge C_1 W_0(r)/(1+C_2r)$ with positive fixed constants, exactly as in the manuscript. Choose a fixed $R>1$ so this exceeds two for $r\ge R$. Meanwhile $M(0)/n=1+O(N^{-1})$.

### Uniform derivative control down to the shrinking cutoff

Let $H=yh_{\rm in}$ for the long arm. For $r\in[\delta,R]$, $k=N^4\sqrt r$ and $kt=N\sqrt r\gtrsim\sqrt N$ under $Nh\ge1$. The exact band formula in threshold.tex gives $h_B/k=1$ up to exponentially small errors in $C^2$. Indeed the dimensionless terminal load is $N^{-4}\tanh((D-y-t)\sqrt r)$, bounded with derivatives at most polynomial in $N$, and the difference from one has a factor $1-\tanh(kt)$. The denominator stays bounded below by one. Consequently the long-gap formula can be written
\[
 H=\frac{1+N^{-4}(k/h_B)\tanh(y\sqrt r)}
          {N^{-4}(k/h_B)/(y\sqrt r)+F(y^2r)},\qquad
 F(z)=\tanh(\sqrt z)/\sqrt z .
\]
The denominator stays bounded below, $F$ is analytic at zero, and differentiating powers of $r$ gives
\[
 \|H-1\|_{C^2[\delta,R]}=O(N^{-2}+N^{-3}\delta^{-5/2})=o(1).
\]
For example, the numerator correction has $C^2$ size $O(N^{-5}\delta^{-3/2})$ and the small denominator correction has size $O(N^{-3}\delta^{-5/2})$. The products of first derivatives of these corrections are also $o(1)$. At an individual rate we have the finer bound
\[
 |H-1|=O(N^{-2}r+N^{-3}r^{-1/2}).
\]
The normalized transfer is exactly
\[
 M/n=(P+Xu)/n+YH/(r\theta bm)+GH/\theta .
\]
The first term has $C^2$ size $O(N^{-1})$ and the second $O(N^{-4}\delta^{-3})=o(1)$. Thus $M/n-G/\theta=o(1)$ in $C^2[\delta,R]$ even for moving profiles and $h$ of order $N^{-1}$.

The square identity in short.tex gives
\[
     (W_0^2 G')'\ge W_0^2 W_0''\phi .
\]
This has a strictly positive uniform lower bound on $[0,R]$ because $W_0''(0)>0$ and its Taylor coefficients are nonnegative. Hence $(W_0^2(M/n)')'>0$ on $[\delta,R]$ uniformly for sufficiently large $N$. This avoids extracting a limiting short profile or identifying its minimizer.

### Tie and exact count

At $\theta_-$ the lower bound on $G$ and the uniform approximation put all of $[\delta,R]$ strictly above $M(0)$. At $\theta_+$,
\[
 \frac{M(r_0)-M(0)}n=
 \frac{G(r_0)}{\theta_+}-1+
 O\left(\frac hN+\frac1{N^4h}+\frac h{N^2}+\frac1{N^3\sqrt h}\right).
\]
The first error uses the difference of $P+Xu$ from its value at zero. Bounding these two terms separately would lose the claimed scale. The leading term is at most $-dh^2/4$. Relative to $h^2$ the first error is $O(1/(Nh))$ and the others tend uniformly to zero for $Nh\ge1$. Increasing the required constant in $Nh\ge C$ gives a strict improvement. The minimum over the compact interval depends continuously on $\theta$. At a tie its point of attainment is interior by the exclusion bounds. Strict increase of the weighted derivative gives uniqueness there and positive second derivative. There are exactly two global minima. At fixed $K$ strict endpoint derivative, strict comparisons on compact sets and the positive weighted derivative margin survive smoothing of the long band. At arbitrarily high rates use $M\ge P$. Smoothing the fixed short profile is unnecessary unless smooth versions of both arms are requested.

### Consequences

The fixed-path threshold in terms of $K L^2$ is $8a/3$. Below or at that bound use short.tex with the path value of $a$. Above it, using the last three quarters of the short segment at density $K$ and one elsewhere gives $p=3s^2/8+O(K^{-1})$. A strictly interior band with a small endpoint buffer gives the same strict conclusion. For $s$ near the threshold one may also choose the buffer to tend to zero faster than $K^{-1/8}$. In particular the construction gives an upper gap $O(K^{-1/8})$ in the finite-$K$ best length-only constant for a fixed path and fixed long length. The subsequent necessary-audit.md supplies a matching lower estimate up to constants.

## Checks on the original arguments and arithmetic

- The elementary mass inequality is sharp in the relaxed range $0\le w\le K$. For $1\le w\le K$ the refined fixed-mass envelope has crossing at $(K\ell-m)/(K-1)$ and integral $[m^3-K^2(m-\ell)^3/(K-1)^2]/3$, exactly as stated. The derivative of $(x+(a^{-1}+r)x')/x^2$ is $(a^{-1}+r)(xx''-2(x')^2)/x^3$. The displayed product identity in short.tex expands correctly. For an absent selected segment one simply omits that summand. No division by its zero response is needed.
- In threshold.tex the unit-path restrictions on $\sigma$ are feasible for every strictly interior junction. The limiting massless terminal piece and initial gap are correct, and the admittance normalization is unchanged for the reversed assignment. The identifications $v/n=h_{\rm in}/(r n_0)$ and mixed term $G_N y h_{\rm in}/\theta$ do require using the unscaled mass $n_0$ in $y$. The manuscript does so. The compact comparison, continuity of the minimum and smoothing arguments are sufficient for the claimed exact count.
- I ran threshold_certificate.py and independently evaluated its signs with rational arithmetic using the spatial integral $mp=a^3/3+(3aK)a^2+2a(3aK)^2$ for the short arm, here $a=L/4$. The exact excess is $128381918209/140625000000000000000000$. Numerically $p-1/12$ is about $3.424\times10^{-13}$ and the certified upper bound on $(M''/2)/(cnm)$ at slope zero is about $-1.673\times10^{-13}$. The initial and terminal slope comparison margins after dividing by $m$ are both about $0.5$. The long-arm bound $q\le nt+1/n$ at the initial position follows from the minimum of two independent samples, since both are from the background with probability $1/n^2$. The variance expression follows from self-adjointness of the Green kernel. The argument only requires continuity and the first slope crossing, not monotonicity of that slope. This certificate establishes coexistence without counting all positive minimizers, as the manuscript correctly notes.
