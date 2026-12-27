# From the graph generator to a first-passage time

[RealRestart.Transition.diffusions](../../real/SemigroupDiffusionReal.lean) proves the optimization theorem for the expected first visit of an absorbing Markov process. The formal statement quantifies over a single medium and all reset rates, including zero. [RealRestart.Transition.independentResets](../../real/SemigroupCommonReal.lean) realizes the launch process for all nonnegative rates on one probability space using independent no-reset samples and unit exponential thresholds.

## Statement

Take a metric tree with a target $a$, a junction, and a launch point $p$. The target-to-junction distance is $c>0$, the junction-to-launch distance is $b\geq0$, and $b+c=1$. Reflecting edges of lengths $d,e\geq0$ extend from the launch point and junction respectively. Endpoints of any zero-length edge coincide. The speed densities on the launch-to-target segment and the two extensions satisfy $1\leq w\leq K$ on their closed intervals. On each interval and for every $\epsilon>0$ there is a nondecreasing function $F_\epsilon$ with

$$
|w(y)-w(x)|\leq F_\epsilon(y)-F_\epsilon(x)+\epsilon,\qquad x\leq y.
$$

This is the exact regularity hypothesis [Reg](RegOsc.lean) in [Medium](ArborSolution.lean). No compatibility of the density values on different edges at vertices is required. In the graph orientation the primary density is reversed on the trunk and bridge.

For each $r\geq0$ the [Feller theorem](Semigroup.md) gives an absorbing semigroup $A_t$ on continuous functions. On the open edges its generator is

$$
\mathcal L_r f=w^{-1} f''+r(f(p)-f).
$$

The domain uses the integrated edge equations, a continuous generator value vanishing at $a$, balance of outgoing slopes at each attached vertex, and reflection at free ends. This specifies the time scale, including the coefficient of the second derivative.

There is a unique family of probability kernels $P_t$ for this Feller specification. Given any initial site $x$, there is a stochastic process $Y$ with initial value $x$ and these transition kernels. Every trajectory is right continuous on $[0,\infty)$ and has a left limit at each $t>0$. Almost surely the sample path is continuous when $r=0$. For $r>0$, almost surely every discontinuity is a jump to $p$. Its natural history is $\mathcal F_s=\sigma(Y_u:0\leq u\leq s)$. For $0\leq s\leq t$, every $E\in\mathcal F_s$ and every Borel set $D$ in the graph,

$$
\mathbb P(E\cap\{Y_t\in D\})
=\int_E P_{t-s}(Y_s,D)\,d\mathbb P.
$$

The random time $\tau=\inf\{t\geq0:Y_t=a\}$ is finite and attained, and $\{t\geq0:Y_t=a\}=[\tau,\infty)$ on every trajectory. In particular $\{\tau\leq t\}=\{Y_t=a\}$ for $t\geq0$, so $\tau$ is a stopping time. The formal statements are [Markov](../../real/SemigroupEvents.lean), [Paths, Absorbed.first and Absorbed.stopping](../../real/SemigroupPaths.lean).

If $S_x(t)$ denotes the killed survival function and $U$ is the zero-boundary Poisson solution for unit reward, then

$$
\mathbb P_x(\tau>t)=P_t(x,\{a\}^c)=S_x(t),\qquad
\mathbb E_x\tau=\int_0^\infty S_x(t)\,dt=U(x).
$$

Here $U$ obeys the integrated equation $-\mathcal L_r U=1$ on the edges with the stated spatial matching and reflection. The unit reward need not vanish at the target. At $p$ this expectation is precisely the curve `physicalMean` in [JunctionLink.Result](JunctionLink.lean), which includes attainment of a global minimum. [Absorbed.mean](../../real/SemigroupPaths.lean) also transfers the expected value to any other probability space with measurable coordinates, these one-time marginals and the same interval form of the hit set.

## Proof

**Transition kernels.** Draw the two primary segments and the rear extension collinearly and the side extension perpendicularly. Use the compact subspace topology of this [drawing](../../real/SemigroupSpace.lean). Equality of values at attachments gives a correspondence between joined continuous functions and continuous functions on the drawing. For each $t\geq0$ and $x$, the positive unital functional $f\mapsto A_tf(x)$ gives a probability measure by Riesz representation. Continuity of its integrals against every continuous test gives weak continuity in $x$. Lower semicontinuity on open sets then yields measurability as a kernel. Equality of continuous integrals proves the Chapman–Kolmogorov equations and [uniqueness](../../real/SemigroupKernelReal.lean). The probability outside the target is the supremum of expectations of continuous tests valued in $[0,1]$ and zero there. [TreeLaw](../../real/SemigroupTreeKernel.lean) identifies this supremum with the killed survival function even when $t=0$ or $x=a$.

**Consistent observations.** Use the compact space of all real-indexed [records](../../real/SemigroupRecords.lean) with the Borel sigma algebra of the product topology. For each finite set of times impose the initial condition and the Markov identity tested against continuous functions of the current observation and continuous functions of the finite past. Negative indices impose no transition constraints. To extend a grid, append its largest time and resample that coordinate from the kernel applied to the previous last coordinate. The semigroup law recovers the constraints with earlier conditioning times. Each constraint is closed under weak convergence. A finite union of grids supplies a common refinement, so compactness of probability measures on the record space gives [one law satisfying all constraints](../../real/SemigroupPathSpace.lean).

**Absorption at all times.** For any fixed $0\leq s\leq t$ the sampled process satisfies $X_s=a\Rightarrow X_t=a$ almost surely. To see this, let $R$ be the distance from $X_t$ to $a$ and let $H=A_{t-s}(\operatorname{dist}(\cdot,a))(X_s)$. The Markov identity gives $\mathbb E[(\epsilon-H)^+R]=\mathbb E[(\epsilon-H)^+H]\leq\epsilon^2$. Thus $\mathbb E[1_{\{H=0\}}R]\leq\epsilon$, and $H=0$ whenever $X_s=a$.

The exceptional set in this statement can depend on both times. Define a measurable [clock](../../real/SemigroupClock.lean) by the infimum of the nonnegative rational times of target observations, with the empty infimum set to infinity. At any fixed $t$, almost surely $X_t=a$ implies clock $\leq t$, and clock $<t$ implies $X_t=a$. These implications use only countably many pairs. The probability that the clock exceeds $t$ lies between $S_x(t+h)$ and $S_x(t)$ for every $h>0$. Right continuity and decay give a finite clock almost surely whose survival event agrees with $\{X_t\ne a\}$ almost surely at each fixed time. [The corrected process](../../real/SemigroupStoppedPath.lean) enforces the initial value, uses the target from the corrected clock onward and removes stray earlier target observations. It agrees with the original process almost surely at each fixed time. Consequently every finite set of observations retains its law.

**Full history.** Zero sets of continuous finite-coordinate tests form a generating family closed under intersections. Continuous approximations of their indicators and dominated convergence extend the identity to these events. A [monotone class argument](../../real/SemigroupCondition.lean) gives the identity for every event in the natural past. Equality of the resulting measures on continuous future tests extends it to all Borel future events.

**Integrability.** The semigroup proof identifies $U(x)$ with the supremum of all finite lower sums of $S_x$. Put $m(t)=\mathbb E[\min(\tau,t)]$. For $0\leq s\leq t$,

$$
(t-s)S_x(t)\leq m(t)-m(s)\leq(t-s)S_x(s).
$$

The first inequality bounds every finite lower sum by the corresponding $m(t)$. On a uniform grid of spacing $h$, the difference between the upper and lower endpoint sums telescopes to at most $h$. The second inequality therefore gives $m(t)\leq U(x)+h$ by extending the grid beyond $t$. Let $h$ decrease to zero and then let the truncation increase to infinity. [Monotone convergence](../../real/SemigroupExpectation.lean) yields both integrability and the asserted expectation.

## Why a càdlàg version exists

A modification at individual times preserves the Markov identities but can change the first hit. The following construction preserves the clock simultaneously at all times.

Call $h$ excessive if it is continuous and nonnegative and $A_t h\leq h$ for $t\geq0$. The two coordinates $f_i$ of the planar drawing are continuous, nonnegative and zero at the target. Let $H_i$ solve $-\mathcal L_r H_i=f_i$ with zero target value. Positivity and the occupation identity give excessivity of $H_i$ and of $U$. The semigroup law gives the same inequality for $A_q H_i$ at every nonnegative rational $q$. Since

$$
\lim_{q\downarrow0}\frac{H_i-A_q H_i}{q}=f_i,
$$

these [countably many excessive functions](../../real/SemigroupTreeCriterion.lean) separate points. Also $U$ is zero precisely at the target.

For each such function $h$, the rational observations $Z_q=h(Y_q)$ form a nonnegative supermartingale. On a finite grid, hold one unit after $Z$ first falls to or below $\alpha$ until it reaches or exceeds $\beta$, and repeat. The expected gain is nonpositive. For $0\leq\alpha<\beta$, each completed upcrossing earns at least $\beta-\alpha$ and the outstanding loss is at most $\alpha$. Hence the probability that some finite rational grid exhibits $k$ upcrossings is at most $\alpha/[k(\beta-\alpha)]$ by a [directed union over grids](../../real/SemigroupCrossBound.lean). Almost surely all rational bands and all separating functions have bounded counts. Distinct one-sided cluster points would give arbitrarily many upcrossings of a separating rational band. Compactness therefore yields both one-sided limits along the rationals at every positive time and a right limit at zero. Taking right limits produces a [càdlàg path](../../real/SemigroupCadlag.lean).

There is a further [boundary estimate](../../real/SemigroupSeparation.lean). For fixed rational $q$ and $\delta,\eta>0$, the probability that some rational observation of $U(Y)$ up to $q$ is at most $\delta$ but $U(Y_q)\geq\eta$ is at most $\delta/\eta$. On finite grids condition at the first low observation and apply the supermartingale inequality. Pass to all rationals by a directed union. Almost surely, for every rational $q$ with $Y_q\ne a$, the preceding rational observations of $U(Y)$ are bounded away from zero. For any $t<\tau$, choose $q$ between $t$ and $\tau$. The right limit at $t$ cannot be the target. For $t\geq\tau$ it is the target by absorption.

At each fixed $t$, let $Z_t$ now denote the right limit of the graph-valued path. Strong continuity and the Markov identity imply $\mathbb E[(h(Z_t)-h(Y_t))^2]=0$ by taking limits of the two second moments and the mixed moment. The countable separating tests imply [equality almost surely at that time](../../real/SemigroupVersionLaw.lean). On one measurable exceptional set of probability zero, including any failure of the prescribed initial value, use the deterministic path staying at $x$ until the clock and then at $a$. These [regularized paths](../../real/SemigroupRegularize.lean) retain the clock, all finite-dimensional laws, and the full deterministic-time Markov identity by the same extension argument.

## Stopping times

The process has the strong Markov property at all finite nonnegative stopping times $\sigma$ for the natural filtration. For $t\geq0$, each $E\in\mathcal F_\sigma$ and each Borel $D$,

$$
\mathbb P(E\cap\{Y_{\sigma+t}\in D\})
=\int_E P_t(Y_\sigma,D)\,d\mathbb P.
$$

To prove this, round $\sigma$ up to the next multiple of $h=1/(n+1)$, leaving exact multiples fixed. On the event that the rounded time is $kh$, its intersection with $E$ is measurable at $kh$. Sum the deterministic-time identity for continuous tests over all $k\geq0$. Right continuity of the paths and continuity in the initial point of $A_t f$ permit dominated convergence. Continuous tests determine the two finite measures. To check the measurability of $Y_\sigma$ at $\sigma$, use the same approximation with the evaluation times capped at each deterministic horizon. This proves measurability of the state at $\sigma$ on the event that it falls within the horizon. The [formal result](../../real/SemigroupStopping.lean) identifies the stopped history with Mathlib's sigma algebra for a stopping time, supplies the measurability of the conditional probability and identifies the target clock with Mathlib's hitting time.

## Where jumps can occur

The following estimate handles densities with jumps. Write $T_t$ for the killed semigroup. If $B$ has zero target value and satisfies the integrated edge equations and spatial conditions with $\mathcal L_r B\leq0$, then $T_tB\leq B$. In the discrete construction, a time step $h$ updates $V$ to $V'$ by the elliptic equation

$$
(h^{-1}-\mathcal L_0)V'=(h^{-1}-r)V+rV(p).
$$

For $h^{-1}\geq r$ the right side preserves order. Substituting $B$ on the left gives at least the corresponding right side. The elliptic comparison principle therefore bounds every iterate starting at $B$ by $B$. Pass to the semigroup limit and use uniqueness. This [comparison](../../real/SemigroupDissipation.lean) needs no continuity of the signed generator value.

For a distinct ordered pair $(x,y)$, assume also $y\neq p$ if $r>0$. Center a [smooth bump](../../real/SemigroupPlaneBump.lean) at the planar image of $y$. Choose its support sufficiently small that the test $F$ equals one near $y$, zero near $x$ and zero at $p$ if $r>0$. Use a plateau around the center and exclude the other vertex positions from the support. Then $F$ is locally constant at every vertex. Its absolute edgewise second derivative $G$ is continuous, zero at the vertices and zero near $x$. We have $\mathcal L_r F\leq G$ by the density lower bound. In particular $F$ itself need not belong to the generator domain.

Let $H$ be the zero-boundary potential of $G$. Apply comparison to $B=F-F(a)+H$ and use the generator identity for $H$. Uniformly over the graph,

$$
A_h F\leq F+H-T_h H=F+hG+o(h).
$$

Thus some neighborhoods $I$ of $x$ and $J$ of $y$ satisfy $\sup_{z\in I}P_h(z,J)=o(h)$. On a uniform grid in $[0,L]$ the probability of an adjacent pair of observations in $I\times J$ is at most $\epsilon L$ on all sufficiently fine grids. A càdlàg jump with left and right states in this rectangle would force such a pair on every sufficiently fine grid. The [grid estimate](../../real/SemigroupNoCross.lean) makes this event null. Countably many rectangles cover all the pairs under consideration by second countability. Taking all positive integer horizons proves the [jump restriction and continuity at zero rate](../../real/SemigroupJumpLaw.lean).

## The first-reset identity

Write $Q_t$ for the absorbing semigroup at rate zero and $R_t$ for the absorbing semigroup at rate $r$. Set $q_s(x)=\mathbb P^{(0)}_x(\tau>s)$. For every continuous $f$ and $t\geq0$ there is an identity of [transition integrals](../../real/SemigroupTreeRenewal.lean),

$$
R_t f(x)-f(a)= e^{-rt}(Q_t f(x)-f(a))+
 \int_0^t r e^{-rs} q_s(x)\,[R_{t-s}f(p)-f(a)]\,ds.
$$

First assume $f(a)=0$ and $f$ is in the generator domain of $R$ with generator value $g$. The integrated spatial equation then gives the zero-rate generator expression $g+rf-rf(p)$ on the open edges. At the target this expression can be nonzero. One must therefore use the killed evolution on that reward. The [zero-rate occupation identity](../../real/SemigroupRemoveReset.lean) and continuity of its integrand at positive times give

$$
\frac{d}{ds}Q_s f(x)=Q_sg(x)+rQ_sf(x)-rq_s(x)f(p),\qquad s>0.
$$

The uniform generator limit and contractivity put $R_v f$ in the rate-$r$ domain with generator value $R_vg$. Apply the preceding differentiation rule with that function and differentiate the parameter $v=t-s$ using uniform convergence of the difference quotient. The contributions of $g$ cancel. On $0<s<t$ we obtain

$$
\frac{d}{ds}\Big(e^{-rs}Q_s(R_{t-s}f)(x)\Big)
=-r e^{-rs} q_s(x)R_{t-s}f(p).
$$

The function and derivative expression extend continuously to both endpoints. Integration gives the formula on the generator domain. To approximate a continuous $f$ vanishing at $a$, solve $-\mathcal L_r H=f$ with zero boundary value. The domain functions $(H-R_hH)/h$ converge uniformly to $f$. Contractivity and $0\le q_s\le1$ permit passage to the limit. Subtracting a constant gives the [general identity](../../real/SemigroupRenewal.lean).

## Independent first reset

For $r>0$, sample three independent quantities. Take an exponential variable $B$ of rate $r$, a zero-rate process $Z$ from $x$ with lifetime $\tau$, and a rate-$r$ process $Y$ from $p$ with lifetime $\sigma$. Define

$$
W_t=\begin{cases}
Y_{t-B} & B<\tau,\ B\le t,\\
Z_t & \text{otherwise}.
\end{cases}\qquad
\tau_W=\begin{cases}
B+\sigma & B<\tau,\\
\tau & B\geq\tau.
\end{cases}
$$

[This path](../../real/SemigroupSplice.lean) is càdlàg and has target set $[\tau_W,\infty)$, including when the clock and death coincide. The construction assigns a positive value to the clock on the null set of nonpositive samples. Right continuity ensures measurability at the shifted time. The product measure and these explicit paths realize the full rate-$r$ diffusion from $x$.

For the Markov identity take $0\le s\le t$, a continuous function $F$ of finitely many observations through $s$, and continuous $f$ with $f(a)=0$. At a fixed clock value $0<b\le s$, condition on the first path. If $\tau\le b$, both payoffs vanish. Otherwise $F$ is a continuous finite-coordinate history of the independent continuation through $s-b$, so its Markov identity applies. For $b>s$ the observed history belongs to $Z$. Conditional on $Z_s=y$, the remaining expected payoff is

$$
L(b,y)=\begin{cases}
q_{b-s}(y)R_{t-b} f(p) & s<b\le t,\\
Q_{t-s}f(y) & b>t.
\end{cases}
$$

Indeed, in the first case only paths with $\tau>b$ contribute. Continuous approximations of the indicator of the complement of the target give this [survival factor](../../real/SemigroupAliveTest.lean). Integrating $L$ over $b>s$ against the exponential density gives $e^{-rs}R_{t-s}f(y)$ by the first-reset identity. This is also the clock integral for the payoff $R_{t-s}f(W_s)$. Fubini's theorem now yields

$$
\mathbb E[F(W) f(W_t)]=\mathbb E[F(W) R_{t-s}f(W_s)].
$$

The centered restriction is removed by adding constants. The [spliced process](../../real/SemigroupRegeneration.lean) therefore has the specified transition law, first-passage mean, jump constraints, and strong Markov property.

## Independent attempts and all rates on one space

The one-step decomposition can be iterated with no appeal to a stopping time of an external clock. From launch, take independent pairs $(E_i,Z^{(i)})_{i\ge0}$, each with the product of a unit exponential law and the zero-reset diffusion law. Let $T_i$ denote the lifetime of $Z^{(i)}$. For $r>0$ set

$$
 N_r=\min\{i\ge0:E_i\ge rT_i\},\qquad
 A_n=\sum_{i=0}^{n-1} E_i,\qquad
 \tau_r=A_{N_r}/r+T_{N_r}.
$$

Concatenate the paths up to their respective exponential rings $E_i/r$ for $i<N_r$ and then use the entire final path. A reset is counted when the clock wins, including a reset which causes no visible change of state. A tie is counted as a successful hit.

The formal [independence hypothesis](../../real/SemigroupTrialSuccess.lean) says that reading one pair and returning the unused input preserves the product of the exponential law, the no-reset law and the original input law. It follows that the probability of at least $n$ accepted resets is $p_r^n$, where $p_r=\mathbb P(E_0<rT_0)<1$. Indeed there is some $L$ with $\mathbb P(T_0\le L)>0$, and the independent clock has positive probability of exceeding $rL$. Thus the algorithm uses finitely many pairs almost surely.

To verify its law, append an independent sample of the already constructed rate-$r$ diffusion after the first $n$ pairs if none has reached the target. Each such [finite approximation](../../real/SemigroupRepeated.lean) has the full transition law by induction on $n$. After the first successful pair all the approximations agree at every time, including the first hit, irrespective of the appended sample. The limit [depends only on the pairs](../../real/SemigroupTapePath.lean). It uses the first no-reset path on the null set with no successful pair. Measurability follows by case distinction on the first success. Bounded convergence for continuous functions of finitely many past and future observations transfers the Markov identities to the [limit on the original space](../../real/SemigroupReplayLaw.lean). The strong Markov and hitting-time statements follow as above. From a different starting site one adds a single independent initial attempt at that site.

For this hypothesis one may use the [canonical sequence space](../../real/SemigroupIndependent.lean) with Mathlib's infinite product measure. The [head-tail identity](../../real/SemigroupHeadTail.lean) follows by checking finite boxes after prepending a fresh coordinate. In the [common launch experiment](../../real/SemigroupExperimentReal.lean) at $r=0$ simply use the first no-reset sample. Every sample with strictly positive first threshold and finite first duration has a neighborhood to the right of zero on which the first attempt always wins, so the path itself is unchanged. The [joint measurability statement](../../real/SemigroupCommonPath.lean) covers the state as a function of observation time, rate and sample, and the first-passage time and number of resets as functions of rate and sample. To prove it carry the rate through the splitting operation as an extra parameter. The same measurable finite-attempt algorithm applies, with each clock divided by the retained parameter.

**Pathwise comparison.** [One event of probability one](../../real/SemigroupSharedClock.lean) suffices for every positive rate. Intersect the events of completion at the positive integer rates. Completion at a given rate implies completion no later in the list for every smaller rate, so $N_r$ is nondecreasing. At any given $r>0$ every earlier attempt has a strict loss $E_i<rT_i$. These finitely many inequalities persist for all sufficiently close rates below $r$, where the winning attempt still wins. Hence $N_r$ is locally constant on the left, and $\tau_r$ is left continuous. There are only finitely many changes of $N_r$ below any fixed rate.

The normalized lifetime $r\tau_r$ is nondecreasing for each sample on this event. For two rates selecting the same final pair this follows from the displayed formula. For $r<s$ with $N_r<N_s$ use

$$
 r\tau_r=A_{N_r}+rT_{N_r}\le A_{N_r+1}\le A_{N_s}\le s\tau_s .
$$

This comparison makes no monotonicity claim for the unscaled mean lifetime.

## Scope of this construction

The theorem uses the uncompleted natural filtration and stopping times finite on every trajectory. The common jointly measurable construction is for the launch point. Other starting sites use their own no-reset initial path followed, upon a ring, by the common launch experiment. No joint selection of these initial paths in the starting site is asserted. The pathwise clock and index comparison is simultaneous in rate. Assertions of almost sure regularity of the diffusion and Markov identities hold for each fixed rate. No Borel measure on a Skorokhod path space is needed for these statements.

