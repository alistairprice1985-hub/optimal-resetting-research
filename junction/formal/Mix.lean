import MixStep
import MixJet
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Mix
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a q u v w : Nat → R} {Q m x y z r : R}
variable {X : R → Jet R}

theorem response (d : Data a q Q m) (s : ∀ r, 0 ≤ r → Has a q r (X r)) :
    Response X := by
  refine ⟨⟨?_,?_⟩, fun r hr => Has.tail d hr (s r hr)⟩
  · apply derivative
    intro r hr
    have h := s r hr
    refine ⟨Q^2*(X r).v,mul_nonneg sq_nonneg (h.tail d hr).nn,?_⟩
    intro y hy
    have z := combine (fun i => (d.nn hr i).1) (fun i => (d.nn hy i).1)
      (fun i => (d.nn hr i).2.1) h.val (s _ hy).val h.neg
      (fun i => (d.step hr hy i).1)
    obtain ⟨p,k⟩ := z
    grind
  · apply derivative
    intro r hr
    have k := s r hr
    obtain ⟨z,ez,sz⟩ := k.sec
    refine ⟨3*Q^2*(-(X r).d),mul_nonneg (by have := sq_nonneg (a:=Q); grind)
      (k.tail d hr).dec,?_⟩
    intro y hy
    have p := combine (fun i => (d.nn hr i).2.1) (fun i => (d.nn hy i).2.1)
      (fun i => (d.nn hr i).2.2) k.neg (s _ hy).neg sz
      (fun i => (d.step hr hy i).2)
    obtain ⟨l,t⟩ := p
    rw [ez]
    grind

theorem Data.realize (hc : CompleteUnit R) (d : Data a q Q m) :
    ∃ X : R → Jet R, Response X ∧ ∀ r, 0 ≤ r → Has a q r (X r) := by
  classical
  let X := fun r : R => if h : 0 ≤ r then Classical.choose (d.has hc h) else (⟨0,0,0⟩ : Jet R)
  have s : ∀ r, 0 ≤ r → Has a q r (X r) := by
    intro r hr
    unfold X
    rw [dif_pos hr]
    exact Classical.choose_spec (d.has hc hr)
  exact ⟨X,response d s,s⟩

theorem exists_response (hc : CompleteUnit R) (ha : ∀ i, 0 ≤ a i)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ Q) (mass : ∀ n, Moments.partialSum a n ≤ m) :
    ∃ X : R → Jet R, Response X ∧ ∀ r, 0 ≤ r →
      High.Sum (fun i => a i*(1+r*q i)⁻¹) (X r).v ∧
      High.Sum (fun i => a i*q i*((1+r*q i)⁻¹)^2) (-(X r).d) ∧
      High.Sum (fun i => 2*a i*(q i)^2*((1+r*q i)⁻¹)^3) (X r).dd := by
  obtain ⟨Y,y,t⟩ := Data.realize hc (show Data a q Q m from ⟨ha,hq,mass⟩)
  refine ⟨Y,y,?_⟩
  intro r hr
  have h := t r hr
  obtain ⟨z,eq,sec⟩ := h.sec
  refine ⟨h.val,?_,?_⟩
  · rw [show (fun i => a i*q i*((1+r*q i)⁻¹)^2) = g a q r by
      funext i; unfold g f S; grind]
    exact h.neg
  rw [show (fun i => 2*a i*(q i)^2*((1+r*q i)⁻¹)^3) = (fun i => 2*j a q r i) by
    funext i; unfold j g f S; grind,eq]
  constructor
  · intro n
    rw [Count.sum_scale]
    exact mul_le_mul_of_nonneg_left (sec.1 n) (by grind)
  · intro c l
    apply High.mulSup sec.2 (by grind)
    intro n
    rw [←Count.sum_scale]
    exact l n

#print axioms response
#print axioms Data.realize
#print axioms exists_response
end Short.Mix
