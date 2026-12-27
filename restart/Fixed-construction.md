# A polynomial correction construction for uniform interpolation

Research notes by AI utilising a research process developed by Alistair David Bates Price. This is an alternative proof on an explicit family. No independent priority claim is made. See [the Lean scope](Fixed-scope.md) for the verified statements.

## A dense irreducible model in every dimension

Fix $n\ge0$, let $d=n+1$ and index the transient states by $0,\ldots,d$. Let $\pi$ be uniform and write $\bar v=\pi v$. Define
\[
 (Jv)_1=\bar v,\qquad
 (Jv)_j=v_{j-1}-\bar v\quad(2\le j\le d),\qquad
 (Jv)_0=-\sum_{j=1}^d(Jv)_j .
\]
Take the negative generator
\[
 H=2I-\mathbf1\pi-\delta J,\qquad 0<\delta<(d+1)^{-2}.
\]
Every entry of $J$ has modulus at most $d+1$. Thus $-H$ has strictly positive off-diagonal entries and $H\mathbf1>0$. Every state kills directly. The column sums give $\pi H=\pi$. To see the spectral structure, use $\mathbf1$ followed by $b_j=e_j-e_0$ for $1\le j\le d$. In this basis $J$ sends each vector to the next and the last to zero. The matrix $H$ is lower bidiagonal with diagonal $1,2,\ldots,2$ and subdiagonal $-\delta$. This also proves cyclicity from $\mathbf1$.

For $x=(2+r)^{-1}$ and $t=1-x$ put
\[
 v(x)=\mathbf1+\sum_{j=1}^{d}(\delta x)^j b_j .
\]
Direct substitution gives $(H+rI)v=(1+r)\mathbf1$. For a starting law $u$, define $f$ by
\[
 x f(1-x)=\sum_{j=1}^d (u_j-u_0)(\delta x)^j.
\]
Every sufficiently small polynomial of degree at most $n$ occurs. Indeed use its reflected coefficients divided by $\delta^j$ to prescribe the differences and then normalize the total to one. The coefficient-to-law map is affine and continuous. The unreset survival resolvent is
\[
 u(H+rI)^{-1}\mathbf1=\frac{1+(1-t)f(t)}{1+r}.
\]
Its slow-pole residue is $1+f(0)$. Solving the restart first-step equation gives
\[
 M(t)=\frac{1+(1-t)f(t)}{1-(2t-1)f(t)},\qquad
 M'(t)=\frac{Tf(t)+f(t)^2}{[1-(2t-1)f(t)]^2},\qquad Tf=(tf)' .
\]
Here $M'$ denotes differentiation in the compact coordinate. Small coefficient size makes the denominator positive on all of $[0,1]$.

## Correct the square by polynomial division

Take any list $a_1,\ldots,a_n\in[1/2,1]$, repetitions permitted, and put
\[
 P(t)=\prod_j(1-t/a_j),\qquad \lambda=e(1+e).
\]
The goal is to find $f=\lambda V$ with
\[
 TV+\lambda V^2=P(1+tQ),\qquad |Q(t)|\le 1/2\quad(0\le t\le1).
\]
At zero this implies $f(0)+f(0)^2=e+e^2$, hence $f(0)=e$ on the small branch. On the entire compact interval the derivative then has exactly the designated factors. An infinity slot has $a=1$. It contributes $1/(2+r)$ to the factorization in physical rates. A finite slot corresponding to $s$ contributes $(s-r)/[(1+s)(2+r)]$. Conversion to $d/dr$ contributes another $(2+r)^{-2}$.

Start at $V_0=T^{-1}P$, $Q_0=0$. In the monomial basis $T^{-1}$ divides coefficient $j$ by $j+1$. At step $k$ form the residual
\[
 F_k=TV_k+\lambda V_k^2-P(1+tQ_k)=R_k+tP S_k,
 \qquad \deg R_k\le n.
\]
Update $V_{k+1}=V_k+h_k$ with $h_k=-T^{-1}R_k$ and $Q_{k+1}=Q_k+S_k$. Then exactly
\[
 F_{k+1}=\lambda(2V_k+h_k)h_k.
\]
There is no division by a node difference. Successive synthetic divisions first by $t$, then by $1-t/a_j$, use only constants bounded uniformly on the closed node cube, including the diagonals.

For explicit estimates write $\|\cdot\|$ for maximum coefficient modulus. For polynomials of degree at most $m=2n$ one may bound the remainder and quotient norms by $K\|F\|$, with
\[
 K_0=m+1,\qquad K_{j+1}=K_j[1+(m+1)3^j],\qquad K=K_n.
\]
The estimate follows by adjoining one more linear divisor. The previous quotient evaluated at the new node has modulus at most $(m+1)$ times its coefficient bound. Multiplication by the existing normalized product costs at most $3^j$ in maximum coefficient size, by its coefficient sum. The new quotient is bounded by $(m+1)$ times the old bound by synthetic division. Also $\|P\|\le3^n$. Select $b>0$ small enough that $4(2n+1)Kb\le1$. Choose $L>0$ satisfying
\[
 L(n+1)3^{2n}\le b,\qquad
 2L(n+1)\big[2(3^n+2Kb)+Kb\big]K\le1.
\]
For $|\lambda|\le L$, induction gives
\[
 \|F_k\|\le b2^{-k},\qquad
 \max(\|h_k\|,\|S_k\|)\le Kb2^{-k}.
\]
The residual identity, $\|V_k\|\le3^n+2Kb$ and the elementary coefficient product estimate prove the induction. The series converge uniformly in the parameters. Their limits solve the equation and $\|Q\|\le2Kb$ implies the required pointwise bound. Shrinking $L$ puts the realizing law in any specified neighborhood. Since the coefficient-to-law map is affine, its distance to uniform is $O(|e|)$.

Several additional consequences of this argument have short ordinary proofs. The finite iterates are continuous in the node tuple and $e$, so their uniform limits are continuous. The quotient and remainder are symmetric in the nodes by uniqueness of polynomial division. Among solutions with $\|V\|\le 3^n+2Kb$, subtraction and division by $tP$ give
\[
 \|V-\widetilde V\|\le 2|\lambda|K(n+1)(3^n+2Kb)\|V-\widetilde V\|.
\]
The factor is strictly below one, so the bounded solution is unique. Finally $V_0$ has degree-$n$ coefficient of modulus at least $1/(n+1)$, while $\|V-V_0\|\le2Kb\le1/[2(2n+1)]$. For $e\ne0$ the degree of $f$ is therefore exactly $n$. The pole at $-2$ has full order $n+1$, and the residue at $-1$ is nonzero. The uniform limit continuity, uniqueness and full pole count in this paragraph go beyond the current formal endpoints.

## Global level equations for the same generator

With overhead $h$ write $M_h=(1+hr)M$, level $m=1+c-h$ and $B(t)=1-(2t-1)f(t)$. Then
\[
 (M_h-m)B(t)=-c+[(1+2c)t-c]f(t)+h(1+r).
\]
Consequently any small polynomial $J$ of degree at most $n+1$ agreeing with $-c$ at $a=c/(1+2c)$ can be substituted for the first two terms on the right. Just use $f=(J+c)/[(1+2c)(t-a)]$. For $|a|\le1$ and $1+2c\ge1/2$, synthetic division controls the resulting coefficients uniformly.

At zero overhead use the product $P$ of normalized linear factors, twice for each interior minimum, once for a selected endpoint, multiplied by $-1$ in the endpoint case. Then $P$ is nonnegative on the physical interval. If its parity differs from $n+1$ multiply by $4t-1$, which is strictly positive there. This operation fits the degree budget and sets $P(0)=(-1)^{n+1}$. Since the coefficients are uniformly bounded, $P(a)$ has the same sign and modulus at least $1/2$ whenever $a$ is uniformly small. Choose $c$ small, opposite to that sign, and put $J=-cP/P(a)$. This gives a common level for all the prescribed lists.

With overhead use the unpadded nonnegative product $P$ of degree at most $n+2$. All the rates are finite, so $P(1)>0$. Set
\[
 J(t)=\frac{h}{P(1)}\frac{P(t)-tP(1)}{1-t}.
\]
It is polynomial of degree at most $n+1$ and small for small $h$ at each fixed list. Solve $a+(1-2a)J(a)=0$ by the intermediate value theorem on $[-1/4,1/4]$ and set $c=-J(a)$. This gives the required normalization. Now $J(t)+h(1+r)=h(2+r)P(t)/P(1)$, so the exact desired set attains the level.

## Delayed stationary lists by the same method (ordinary proof only)

This extension avoids taking any limits of divided differences. Fix a list of at most $n+1$ finite rates, map them to the compact coordinate and pad to length $n+1$ by copies of $1/4$. Let $P$ be the monic product of the resulting linear factors. Then $P(1)>0$ and $P'(1)>0$. For overhead $h>0$ put $f=hV$. Multiply the compact derivative of $M_h$ by $(1-t)^2[1-(2t-1)f]^2/h$. Expansion gives the polynomial
\[
 N_h=1+(1-t)^2 TV+h\,U(V),\qquad
 U(V)=(1-t)^2V^2+(1-t)(2t-1)TV+(2-3t)V.
\]
The terms of order $h^2$ cancel. The normalization is strictly positive for $1/2\le t<1$ and small $f$.

In the quotient by $P$ multiplication by $(1-t)^2$ has an elementary inverse. For any input polynomial $Y$ choose an affine polynomial $L$ with $PL$ matching the value and first derivative of $Y$ at one. Subtract $PL$, divide exactly by $(1-t)^2$, then take the remainder modulo $P$. Denote this linear operation by $A$. Thus $(1-t)^2 A(Y)$ agrees with $Y$ modulo $P$. Solve in degree at most $n$ by
\[
 V_{k+1}=-T^{-1}A(1+hU(V_k)),\qquad V_0=-T^{-1}A(1).
\]
On the unit coefficient ball about $V_0$ the polynomial map $T^{-1}A U$ has bounded norm and Lipschitz constant. Taking $h$ so both bounds multiplied by $h$ are below $1/2$ gives an invariant contraction, with limit $V=V_0+O(h)$. The resulting $N_h$ is exactly divisible by $P$. At zero overhead the quotient is
\[
 \frac{1}{P(1)}+(1-t)\frac{P'(1)}{P(1)^2},
\]
since $N_0$ has degree at most $n+2$, value one and derivative zero at one. This is strictly positive on the entire compact interval. Fixed monic division is continuous in coefficients, hence the quotient remains strictly positive for small $h$. Only the requested roots, with exactly the requested orders, occur in the physical interval. The realizing law tends to uniform. The proof gives a uniform threshold on any bounded range of prescribed rates by compactness of the padded node configurations. It supplies no optimal asymptotic for unbounded rates.
