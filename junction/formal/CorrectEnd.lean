import CorrectRun
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
namespace Run
variable (a : Run R)
theorem qSub (hc : CompleteUnit R) :
    ∃ q σ, Cofinal σ ∧ Lim (fun i => (a.f (σ i)).q) q ∧ a.ℓ^4 ≤ 45*(q-a.α^2) := by
  have u := a.norm.sq.up (show (a.S*a.ℓ)^2<(a.S*a.ℓ)^2+1 by grind)
  have l : 0 < (a.S*a.ℓ)^2+1 := by have := sq_nonneg (a:=a.S*a.ℓ); grind
  obtain ⟨q,σ,k,z⟩ := compact hc (fun i => (a.f i).ep) a.eLim
    (fun i => (a.f i).qBound.1) l
    (u.imp (fun i h => le_trans (a.f i).qBound.2 (le_of_lt h)))
  refine ⟨q,σ,k,z,?_⟩
  have t := (a.mass.pick k).sq.sq.le
    ((Lim.const 45).mul (z.sub (a.moments.2.pick k).sq))
    (Late.all (fun i => by have := (a.f (σ i)).varianceBound;grind))
  grind

theorem qPos {q : R} (t : a.ℓ^4 ≤ 45*(q-a.α^2)) : 0 < q+a.w-a.α^2 := by
  have p := mul_pos a.lp a.lp
  have := mul_pos p p
  have := a.wLim.nn (fun i => (a.f i).wp)
  grind

noncomputable def regime (hc : CompleteUnit R) {q : R} {σ : Nat → Nat} (k : Cofinal σ)
    (l : Lim (fun i => (a.f (σ i)).q) q) (t : a.ℓ^4 ≤ 45*(q-a.α^2)) : Regime R where
  f i := (a.f (σ i)).sample hc
  Δi i := a.Δi (σ i)
  Δ := a.Δ
  D := a.D
  d := a.d
  B := (a.η*a.ℓ)⁻¹
  α := a.α
  w := a.w
  q := q
  C := a.C
  L := (a.S*a.ℓ)^3
  eLim := a.eLim.pick k
  excess i := (a.controls (σ i)).1
  lim := a.lim.pick k
  dLim := (((a.nu.pick k).sq.mul (a.dLim.pick k))).congr (fun _ => rfl) (by grind)
  gain := a.gain.pick k
  bLim := a.bLim.pick k
  aLim := a.moments.1.pick k
  wLim := a.wLim.pick k
  qLim := l
  cLim := a.cLim.pick k
  lLim := (a.norm.pick k).cube
  bp := inv_pos_iff.mpr (mul_pos a.etaPos a.lp)
  dp := a.dp
  gainPos := a.gainPos
  gp := a.qPos t

def endpoint := Late (fun i => let f := a.f i
  f.a=0 ∧ (∀ x, Within f.n x → f.β x ≤ 1) ∧ Quadratic f.l ∧
  ∀ t, 0 < t → t ≤ f.n → RampTrial f.l f.β f.Z f.b t)

theorem correction (hc : CompleteUnit R) {g : R} (h : 45*g ≤ 45*a.w+a.ℓ^4) :
    65536*(a.η*a.ℓ)*a.D^2*g ≤ 81*a.Δ^4 ∧
    (a.endpoint → 262144*(a.η*a.ℓ)*a.D^2*g ≤ 243*a.Δ^4) := by
  obtain ⟨q,σ,k,l,t⟩ := a.qSub hc
  let r := a.regime hc k l t
  have p := mul_pos a.etaPos a.lp
  have b : r.B*(a.η*a.ℓ)=1 := Field.inv_mul_cancel (by grind)
  have c := r.correction hc b
  have m : g ≤ r.g := by change g ≤ q+a.w-a.α^2;grind
  have z := mul_le_mul_of_nonneg_left m (mul_nonneg (le_of_lt p) (sq_nonneg (a:=a.D)))
  change 65536*(a.η*a.ℓ)*r.D^2*g ≤ 81*r.Δ^4 ∧
    (a.endpoint → 262144*(a.η*a.ℓ)*r.D^2*g ≤ 243*r.Δ^4)
  change a.η*a.ℓ*r.D^2*g ≤ a.η*a.ℓ*r.D^2*r.g at z
  refine ⟨by grind,?_⟩
  intro e
  have := c.2 ((Late.pick e k).imp (fun _ j => ⟨j.1,j.2.1,j.2.2.1,j.2.2.2⟩))
  grind

theorem midpoint (hc : CompleteUnit R) {ξ : R} (side : 16*(a.η*a.ℓ)=ξ ∨ 8*(a.η*a.ℓ)=ξ)
    (d : 1 ≤ 6*a.D) (g : 45 ≤ 320*(45*a.w+a.ℓ^4)) :
    16*ξ ≤ 3645*a.Δ^4 ∧ (a.endpoint → 64*ξ ≤ 10935*a.Δ^4) := by
  obtain ⟨q,σ,k,l,t⟩ := a.qSub hc
  let r := a.regime hc k l t
  have p := mul_pos a.etaPos a.lp
  have b : r.B*(a.η*a.ℓ)=1 := Field.inv_mul_cancel (by grind)
  have m : 1 ≤ 320*r.g := by change 1 ≤ 320*(q+a.w-a.α^2);grind
  have c := r.midpoint hc b side d m
  exact ⟨c.1,fun e => c.2 ((Late.pick e k).imp (fun _ j => ⟨j.1,j.2.1,j.2.2.1,j.2.2.2⟩))⟩
#print axioms correction
#print axioms midpoint
end Run
end Correct
