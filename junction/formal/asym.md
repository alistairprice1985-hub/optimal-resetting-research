# Coexistence above the fixed-position cutoff

AI utilising a research process developed by Alistair David Bates Price.

## Lean endpoint

`Asym.sharp` in `AsymSharp.lean` takes the same linearly ordered field and `Upper.CompleteUnit` assumptions as the [certified example](band.md). For fixed $b,c>0$ with $b+c=1$ and any $s$ such that $9s^2>4(b^2+c^2)$, there exists $H_0$ such that **for every** $H>H_0$ there is a positive $L$ solving $HL^2=s^2$, and every such $L$ satisfies `Asym.Tie b c H L`. Thus $H$ is a continuous contrast parameter. The proof provides no numerical onset estimate. At $b=c=1/2$ the condition is $s^2>2/9$.

The unit-density path has distances $b$ from reset to junction and $c$ from junction to target. The reflecting length $L<1$ behind reset has density one on the first quarter and $K_s$ on the last three quarters. The other reflecting arm has length one and density $H$ on a strictly interior band with unit background. The proof gives $1<K_s\le H$, and $K_s=H$ whenever $9s^2<4$. Hence a full-height band on each arm works arbitrarily close to the cutoff for every interior junction position. The long band attains the nominal contrast in every example.

At the constructed geometry, for all $r\ge0$ the spatial system has a unique scalar response $M(r)$. The right derivative at zero is positive, $M(0)$ is a global minimum, and at least one $r>0$ attains it too. The theorem leaves open the exact number of contacts and their positive-rate curvature. This Lean proof treats the short arm behind reset, discontinuous speeds and long length one. It does not include the paper's smoothing, reversed orientation, general long length or assertion of exactly two minima. As in [band.md](band.md), the probability interpretation of the deterministic boundary equations remains external. The upper [fixed-position proof](angle.md) assumes regular speeds. These results match in cutoff value, without a formal identification of the two arm regularity classes.

## Construction

The proof uses a constant mass ratio chosen large before taking the short-length limit. This allows both band thicknesses to be proportional to $H^{-1/2}$ and the long band to move over a fixed range independent of $H$. Set
$$
 x=L/4,\quad G=s^2/16=Hx^2,\quad A=(b^2+c^2)/6.
$$
Choose $F\le G$ with $A<6F<1/6$, taking $F=G$ if possible. Put $K_s=F/x^2$, $M_*=3F$. Choose a constant $N>M_*$ large enough for
$$
 b M_*^2/6+cM_*^2 < NcbM_*(6F-A).
$$
Set $Y=M_*/N$, $T=N/G$. The moving band is $[y,y+Tx]$ with $0\le y\le Y$. Its background is unit density even on the part covered by its excess density $H-1$.

The short and long masses $m,n$ and excess $d$ satisfy
$$
 xm=x^2+3F,\qquad xd=N-Tx^2,\qquad xn=x+xd.
$$
The short normalized first moment is
$$
 p=\frac{54F^2+9Fx^2+x^4}{3(x^2+3F)}\to6F.
$$
Write $q$ for the analogous long moment. At $y=0$, $xq\to0$ by the upper bound $q\le nTx+1/n$. At $Y$, $xq$ has lower limit at least $NY=M_*>bM_*$. These strict inequalities yield positive slope and strict global minimality at zero for the initial position, and negative slope for the final one. To exclude an exchange through the boundary, when the initial derivative vanishes we need a negative second-order coefficient. Center the long moment at $dy$. The normalized second moment minus $q^2$ is bounded above by
$$
 (dTx+1)^2+\frac{(d(Y+Tx)+1)^2}{n}.
$$
After multiplication by $x$ this tends to $M_*^2/N$. In the second-order inequality the remaining terms after multiplication by $x^2$ give precisely the strict margin used to choose $N$. Continuity at $x=0$ transfers all strict inequalities simultaneously to a nonempty interval. The existing compact transition lemma then yields a tie at an interior $y$ with strictly positive right derivative at zero.

## Formal links

* `AsymWitness`, `AsymScale`, `AsymProfile`, `AsymChoice`, `AsymCont` and `AsymThreshold` implement the inequalities, scaling identities, continuous extension, choice of constants and uniform quantifiers. The argument uses `DiskProof.positiveRoot` to recover every large contrast.
* `AsymHead`, `AsymMoments`, `AsymArms` and `AsymWeights` instantiate the two laws, moments and spatial equations with independent density heights. They reuse the Darboux integration, Green operators, reflecting flux and solution theory from the certified example.
* `AsymLeg` and `AsymRoad` derive the two partial path transfers from the Volterra pair, including the Taylor coefficients of $C_b S_c$ and $S_b S_c$ at arbitrary positive $b,c$. In particular $(S_b S_c)'(0)=bcA$.
* `AsymJensen`, `AsymBend`, `AsymTree`, `AsymCoexist` and `AsymModel` prove the rate bounds, Taylor sign tests and global transition for $P+Su+(C_bS_c+rS_bS_c u)v$, where $u,v$ are the unscaled reflecting responses. `AsymSpatial` connects this formula to `Short.Vol.Jump` and `Band.Reflects`. `AsymSharp` combines the two branches.

## Reproduction

After building `BandSpatial`, `DiskInv` and `DiskPartition`, run from this directory with Lean 4.28.0.

```sh
for suffix in Witness Moments Head Arms Jensen Bend Tree Coexist Leg Road Weights Model Spatial Scale Profile Cont Choice Threshold Sharp
do
  name=Asym$suffix
  LEAN_PATH=.:../../restart lean -j 1 -o "$name.olean" "$name.lean" || exit 1
done
```

The theorem's printed dependencies are `propext`, `Classical.choice` and `Quot.sound`.
