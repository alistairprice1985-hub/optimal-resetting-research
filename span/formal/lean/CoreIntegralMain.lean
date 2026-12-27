import CoreIntegralProbeShape
import CoreIntegralEndpoint

/-! Quantitative obstruction for physical contacts, with no extra
quadrature, convexity, positivity, or regularity assumptions. -/
noncomputable section
open Set Polynomial Real
namespace BrownianSpan.Layout
open BrownianSpan.Obstruction

variable {n : ℕ} {d : Layout n} {a B s c b : ℝ} {P : ℝ[X]}

/-- The endpoint interpolation equations for an n-site law. -/
structure Interpolates (d : Layout n) (a B s b : ℝ) (P : ℝ[X]) : Prop where
  deg : P.natDegree < 2*n-3
  hits : ∀ i, probe s b P (d.x i) = 1
  tangent : ∀ i, a < d.x i → d.x i < B →
    deriv (fun t => 1-probe s b P t) (d.x i) = 0

/-- The endpoint derivative, weighted by the site and its probability. -/
def variation (d : Layout n) (s b : ℝ) (P : ℝ[X]) :=
  ∑ i, d.p i * (d.x i * deriv (fun t => 1-probe s b P t) (d.x i))

structure Edges (d : Layout n) (a B : ℝ) : Prop where
  ab : a < B
  left : ∃ i, d.x i = a
  right : ∃ i, d.x i = B
  lo : ∀ i, a ≤ d.x i
  top : ∀ i, d.x i ≤ B

theorem Edges.pos (e : d.Edges a B) : 0 < a := by
  obtain ⟨i,rfl⟩ := e.left
  exact d.pos i

theorem cardSitesInt (d : Layout n) : d.tailSites.card = n := by
  rw [tailSites,Finset.card_image_of_injective _ d.inj,Finset.card_univ,Fintype.card_fin]

theorem Pair.quantitative (e : d.Pair s c (n-1)) (endp : d.Edges a B)
    (p : d.Interpolates a B s b P)
    (cdf : ∀ t, a ≤ t → d.massAtMost t * (d.meanSite-a/2) ≤ 2*(t-a/2)) :
    0 < a^3/(6*(d.meanSite-a/2)) ∧
    a^3/(6*(d.meanSite-a/2)) ≤ c * d.variation s b P := by
  have mem (t : ℝ) (w : ∃ i, d.x i = t) : t ∈ d.tailSites := by
    simpa [tailSites] using w
  have l := mem _ endp.left
  have eq := d.atSites (Q:=fun t => probe s b P t = 1) p.hits
  obtain ⟨conv,pos⟩ := probeShape e.sp endp.ab l (mem _ endp.right)
    (d.atSites (Q:=fun t => t ∈ Icc a B) (fun i => ⟨endp.lo i,endp.top i⟩))
    (P:=P) (by rw [cardSitesInt]; exact p.deg) eq
    (d.atSites (Q:=fun t => a < t → t < B →
      deriv (fun x => 1 - probe s b P x) t = 0) p.tangent)
  have hd := p.deg
  exact e.endpoint (by omega) endp.pos endp.lo (eq a l) conv pos p.hits cdf

def Scales (d : Layout n) (a B : ℝ) : Prop :=
  10*B ≤ 37*a ∨ ∃ ν k : ℝ, 0 < ν ∧
    (∀ q : ℝ, 0 < q → (ν^2+q^2)*d.transform q ≤ ν^2) ∧
    exp 1 * ν / 2 ≤ k ∧ ResetSpanCheck.CoreTail.Rows (k*B) (k*a)

/-- Under the scale alternatives the balanced endpoint equation is impossible. -/
theorem Pair.positiveVariation (e : d.Pair s c (n-1)) (endp : d.Edges a B)
    (p : d.Interpolates a B s b P) (bounds : d.Scales a B) :
    0 < d.variation s b P := by
  obtain ⟨l,u⟩ := e.quantitative endp p (d.tailCDF endp.pos endp.top bounds)
  have hp : 0 < c := e.fast ▸ d.timePositive
  exact pos_of_mul_pos_right (l.trans_le u) hp.le

#print axioms Pair.quantitative
#print axioms Pair.positiveVariation
end BrownianSpan.Layout
