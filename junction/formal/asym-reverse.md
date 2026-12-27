# Both orientations at the sharp threshold

AI utilising a research process developed by Alistair David Bates Price.

Asym.Rev.sharp in AsymRevSharp.lean proves a single threshold statement for both short-arm assignments. For each $b,c>0$ with $b+c=1$ and $9s^2>4(b^2+c^2)$, all sufficiently large contrasts $H$ admit a positive $L$ satisfying $HL^2=s^2$. Every such $L$ gives both Asym.Tie and Asym.Rev.Tie. Each geometry has a global minimum at zero with positive right derivative and another global minimum at a strictly positive rate. The two choices may use different density profiles and different positive minimizers.

* In Asym.Tie the short segment attaches behind reset, as in [asym.md](asym.md).
* In Asym.Rev.Tie the short segment attaches to the junction. The same integrated arm and path equations are used, with the arguments exchanged when forming the derivative jump. Both reflecting densities reach $H$ whenever $9s^2<4$ and $9s^2<4(3b^2+c^2)$. These strict inequalities hold throughout a right neighborhood of the sharp threshold for every fixed interior junction. For larger $s$ the short band may have lower density while the other band still attains $H$.

Write $U$ for the short response, $V$ for the long one and $T=C_b S_c$. The reversed spatial mean is
$$
 P+TU+(S+r W U)V.
$$
The order of the terms matters away from the midpoint. AsymRevRoad derives $T(0)=c$, $T'(0)=cJ$ and $6J=3b^2+c^2$ directly from the Volterra coefficients, as well as $T(r)\ge c(1+Jr)$. The previous first-order tests are replaced by
$$
 a_1=1/24+cm(J-p),\quad \beta=1/6+bc m,\quad M'(0)=a_1+n(\beta-q)
$$
in the notation of [asym.md](asym.md). The scaled parameters satisfy $A<6F<\min(1/6,J)$, possible since $J-A=b^2/3>0$. We choose $N$ large enough for the previous margin and also
$$
 M_*^2 c (J-6F)+M_*^2<NcbM_*(6F-A).
$$
The choice $Y=M_*/N$ still makes the final slope strictly negative. At a zero slope one has $q<m$, so the additional Taylor term $qa_1$ is bounded by $ma_1$. The new margin ensures strictly negative second coefficient at every such parameter. AsymRevTest, AsymRevTree and AsymRevCoexist give the transfer argument. AsymRevScale, AsymRevChoice and AsymRevThreshold prove the two simultaneous tests by continuous extension at zero short length. AsymRevSpatial and AsymRevSharp connect the rate objective to the reflecting and jump equations and quantify the conclusion.

No extra analytic hypotheses are assumed beyond the linearly ordered field and Upper.CompleteUnit used in the original construction. The stochastic interpretation of the deterministic equations remains external. Long length one and piecewise-constant speeds are fixed in this proof. It establishes neither exact multiplicity nor the finite-contrast correction. The analytic inputs for that further step are listed in [the independent correction review](../correction-review.md).

After building AsymSharp with Lean 4.28.0, compile AsymRevTest, AsymRevRoad, AsymRevTree, AsymRevCoexist, AsymRevScale, AsymRevChoice, AsymRevThreshold, AsymRevSpatial and AsymRevSharp in that order using the command in [asym.md](asym.md). The printed dependencies of Asym.Rev.sharp are propext, Classical.choice and Quot.sound.
