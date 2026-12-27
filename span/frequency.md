# A second proof of the five frequency bounds

AI utilising a research process developed by Alistair David Bates Price

This supplement to [Sections 7 and 8](paper.md) gives another way to check the small-degree frequency estimates. It works directly with moments of a probability measure. It came from formalizing the paper and uses standard Taylor bounds, polynomial division and the Bernstein basis. We make no priority claim for these tools.

## Normalization

Let $F(1)$ be the launch transform at a fast optimum normalized to $q=1$. Let $\nu>0$ be defined by $T(1)=1/\nu^2$, and put $w=1-F(1)=1/(1+\nu^2)$. Write $\rho$ for the probability obtained by weighting the law of $X$ by $e^{-X}/F(1)$. Its normalization identity is

$$
(1-w)\,\mathbb E_\rho e^X=1.
$$

If the order of contact is at least $2n$, then $F$ agrees with $\nu^2/(\nu^2+q^2)$ through derivative order $2n-1$. Hence the moments $u_j=\mathbb E_\rho X^j$ for $j<2n$ satisfy

$$
u_0=1,\qquad u_1=2w,\qquad u_j=jw\big(2u_{j-1}-(j-1)u_{j-2}\big).
$$

First $w>3/4$. Indeed Jensen gives $(1-w)e^{2w}\le1$. But $1-w-e^{-2w}$ is strictly concave, vanishes at zero and is positive at $3/4$ since $e^{3/2}>4$ from the cubic Taylor lower bound. Also $w>0$.

## Lower polynomials rule out large frequencies

For a list $R$ of $k$ rational points put $A(x)=\prod_{r\in R}(x-r)$. Divide the degree-$N$ Taylor polynomial of $e^x$ at zero by $A^2$ to write it as $P+Q A^2$, with $\deg P<2k$. The quotient has nonnegative coefficients in all rows below, so $P(x)\le e^x$ for $x\ge0$. For each row, expand

$$
(1-w)\sum_j P_j u_j(w)-\frac{10001}{10000}
$$

in the Bernstein basis on the given closed interval. Every coefficient is positive. Here $P_j$ is the coefficient of $x^j$. Whenever $k\le n$, the whole interval is therefore incompatible with normalization.

| $k$ | $N$ | $R$ | Excluded interval for $w$ |
| ---: | ---: | --- | --- |
| 2 | 6 | 1, 3 | $[3/4,4/5]$ |
| 2 | 13 | 1.2, 4.3 | $[4/5,40000/42209]$ |
| 3 | 13 | 0.9, 3.2, 7.3 | $[40000/42209,40000/40961]$ |
| 4 | 14 | 0.7, 2.5, 5.5, 10.3 | $[40000/40961,64/65]$ |

The first two rows give $\nu<0.235$ for $n=2$. Adding the third gives $\nu<0.155$ for $n=3$ and all four give $\nu<0.125$ for $n=4$. Each conclusion also applies if there are more than $n$ support points.

## Upper polynomials rule out small frequencies

Here use the normalized $n$-site rule at the single contact of order $2n$, for $n=2,3$. Its sites are at most eight by Section 3. The two tests use the following constants.

| $n$ | $R$ | $w_0$ |
| ---: | --- | ---: |
| 2 | 1.2, 4.3 | $10000/10529$ |
| 3 | 0.9, 3.2, 7.4 | $2500/2549$ |

Suppose $w\ge w_0$. The checker supplies a polynomial $q_w(x)$ of degree $n$, stored by powers of $x$ in the array **qW**. Its coefficients are polynomials in $w$ in ascending order. The leading coefficient $a(w)$ is positive on the indicated range. The checker verifies $\mathbb E_\rho[X^j q_w(X)]=0$ for $0\le j<n$ identically in $w$. The degree-$(n-1)$ cardinal polynomials on the $n$ distinct sites then give $q_w=0$ at every site.

For $0\le x\le8$ we have

$$
e^x\le U(x)=\sum_{j=0}^{14}\frac{x^j}{j!}+2\frac{x^{15}}{15!},
$$

because each successive ratio in the tail is at most $8/16$. Write $U=P+QA^2$ by polynomial division as before and set $K=Q(8)$. The coefficients of $(K-Q(x))/(8-x)$ are nonnegative. Thus $Q(x)\le K$ throughout the required interval. At every site we have

$$
a(w)^2 e^x \le H_w(x) =
a(w)^2 P(x)+K\big(a(w)A(x)-q_w(x)\big)^2 .
$$

The highest powers in the difference cancel because $A$ is monic. The degree of $H_w$ in $x$ is at most $2n-1$. Consequently the specified moments determine its expected value. In each of the two rows, the polynomial

$$
a(w)^2-(1-w)\sum_j [x^j]H_w(x)\,u_j(w)
$$

has strictly positive coefficients when expanded in powers of $w-w_0$. This contradicts normalization. Converting back from $w$ proves $\nu_2>0.230$ and $\nu_3>0.140$.

## Reproduction

Run **node frequency.js** from this folder. [The program](frequency.js) checks the polynomial identities and signs using exact integer fractions. [Expected output](frequency.txt) is supplied. It has no dependencies outside the JavaScript runtime. The independent [paper calculation](verify.js) uses a different recurrence for the discrete moments after degree $2n-1$.
