import CorrectEnergy
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
namespace Energy
variable {e a b d x z E : Nat → R} {A B D H c δ : R}
theorem extract (hc : CompleteUnit R)
    (cp : 0<c) (bp : 0<B) (ep : ∀ i, 0<e i) (xp : ∀ i, 0<x i) (zp : ∀ i, 0<z i)
    (el : Lim e 0) (al : Lim a A) (bl : Lim b B) (dl : Lim d D)
    (en : Late (fun i => Energy H (a i) (b i) (d i) c (x i) (z i) (e i) (E i)))
    (neg : Late (fun i => E i<0))
    (choice : D=0 ∨ ∃ δ : R, 0<δ ∧ Late (fun i => δ≤z i)) :
    ∃ (X Z : R) (σ : Nat → Nat), Cofinal σ ∧ Lim (fun i => x (σ i)) X ∧
      Lim (fun i => z (σ i)) Z ∧ X^2*Z=0 ∧ D*X^2=0 := by
  have pos := (en.and neg).and (bl.low bp)
  obtain ⟨L,p,v⟩ := limitBound (Lim.const c) cp (((Lim.const H).add al).add dl)
  have ub : Late (fun i => z i≤L+1) := by
    apply (pos.and v).imp
    rintro i ⟨⟨⟨w,n⟩,k⟩,m⟩
    by_cases y : 1≤z i
    · have := w.high n (le_of_lt k) y
      exact YLow.cancel cp (by grind)
    grind
  obtain ⟨Z,σ,k,j⟩ := compact hc ep el (fun i => le_of_lt (zp i)) (by grind) ub
  have zero (τ : Nat → Nat) (l : Cofinal τ) {X : R} (r : Lim (fun i => x (σ (τ i))) X) : X^2*Z=0 := by
    have y := el.pick (k.comp l)
    have t := r.sq.mul (j.pick l)
    have g := (en.pick (k.comp l)).imp (fun _ q => q.tie)
    exact le_antisymm (t.le y (g.imp fun _ e => by grind)) (y.le t (g.imp fun _ e => by grind))
  rcases choice with v|⟨δ,dp,v⟩
  · have d0 : 0<B-D := by grind
    obtain ⟨T,tp,u⟩ := limitBound (bl.sub dl) d0 ((Lim.const H).add al)
    have m : Late (fun i => x i≤T+1) := by
      apply ((pos.and u).and ((bl.sub dl).low d0)).imp
      rintro i ⟨⟨⟨⟨w,n⟩,_⟩,l⟩,o⟩
      by_cases y : 1≤x i
      · have := w.low n y
        exact YLow.cancel o (by grind)
      grind
    obtain ⟨X,τ,l,h⟩ := compact hc ep el (fun i => le_of_lt (xp (σ i))) (by grind) (m.pick k)
    exact ⟨X,Z,_,k.comp l,h,j.pick l,zero τ l h,by grind⟩
  have z0 := (Lim.const δ).le j (v.pick k)
  have q : Lim (fun i => x (σ i)) 0 := by
    intro d p
    have r := mul_pos (mul_pos p p) dp
    apply (((el.pick k).up r).and ((v.pick k).and (en.pick k))).imp
    rintro i ⟨h,j,u⟩
    have a := xp (σ i)
    unfold DiskProof.Close
    by_cases t : d≤x (σ i)
    · have := YLow.product (le_of_lt (mul_pos p p)) (le_of_lt dp)
        (YLow.product (le_of_lt p) (le_of_lt p) t t) j
      have := u.tie
      grind
    grind
  exact ⟨0,Z,σ,k,q,j,by grind,by grind⟩
#print axioms extract
end Energy
end Correct
