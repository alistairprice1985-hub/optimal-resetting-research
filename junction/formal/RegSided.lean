import RegLimits
import RegOccCutoff
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

theorem Sided.reg (p : Sided L f) (hc : CompleteUnit R) (hl : 0 ≤ L) (hk : 0 ≤ K)
    (z : ∀ t, Inside L t → -K ≤ f t ∧ f t ≤ K) : Reg L f := by
  intro e he
  let S : R → Prop := fun x => Inside L x ∧ ∃ H, Modulus x e f H
  have i : S 0 := by
    refine ⟨⟨le_refl _,hl⟩,fun _ => 0,fun _ _ _ _ _ => le_refl _,?_⟩
    intro a b l u r
    have : a=b := by grind
    rw [this]; grind
  obtain ⟨r,j,l⟩ := High.boundedLub hc S i (show 0 < L+1 by grind)
    (fun x s => ⟨s.1.1,by have := s.1.2; grind⟩)
  have v : Inside L r := ⟨j _ i,l L (fun _ s => s.1.2)⟩
  obtain ⟨δ,k,left,right⟩ := p.small v he
  obtain ⟨a,b⟩ := v
  have h : ∃ x, S x ∧ r-δ ≤ x := by
    apply Classical.byContradiction; intro n
    have := l (r-δ) (fun x hx => by
      by_cases c : r-δ ≤ x
      · exact False.elim (n ⟨x,hx,c⟩)
      grind)
    grind
  obtain ⟨x,u,q⟩ := h
  obtain ⟨H,m⟩ := u.2
  obtain ⟨F,o⟩ := m.extend he u.1.1 (j x u) b hk z (left x u.1.1 q)
  by_cases w : L ≤ r+δ
  · exact o.extend he a b (le_refl _) hk z (right L (le_refl _) w)
  have e' : r+δ ≤ L := by grind
  have t : S (r+δ) := ⟨⟨by grind,e'⟩,o.extend he a (by grind) e' hk z
    (right (r+δ) e' (le_refl _))⟩
  have := j (r+δ) t
  grind

theorem Sided.density (p : Sided L w) (hc : CompleteUnit R) (hl : 0 ≤ L)
    (floor : ∀ x, Inside L x → 1 ≤ w x) (upper : ∀ x, Inside L x → w x ≤ K) :
    Density L w := by
  have z : Inside L 0 := ⟨le_refl _,hl⟩
  have k := le_trans zero_le_one (le_trans (floor 0 z) (upper 0 z))
  exact ⟨p.reg hc hl k (fun x hx => ⟨by have := floor x hx; grind,upper _ hx⟩),floor⟩

variable {L₁ L₂ : R} {w₁ w₂ : R → R}
open Occ in
theorem piecewise (hc : CompleteUnit R) (l₁ : 0 < L₁) (l₂ : 0 < L₂)
    (p : Sided 1 w) (p₁ : Sided L₁ w₁) (p₂ : Sided L₂ w₂)
    (flo : ∀ x, Inside 1 x → 1 ≤ w x) (flo₁ : ∀ x, Inside L₁ x → 1 ≤ w₁ x)
    (flo₂ : ∀ x, Inside L₂ x → 1 ≤ w₂ x) (up : ∀ x, Inside 1 x → w x ≤ K)
    (up₁ : ∀ x, Inside L₁ x → w₁ x ≤ K) (up₂ : ∀ x, Inside L₂ x → w₂ x ≤ K)
    (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1)
    (cut : 9*K*L₁^2 ≤ 2 ∨ 9*K*L₂^2 ≤ 2)
    (Q : R → R → Obs R → R)
    (law : ∀ r, 0 ≤ r → Law w w₁ w₂ b c L₁ L₂ r (Q r)) :
    ∃ M : R → Jet R, Curve M ∧ Unimodal M ∧
      ∀ r, 0 ≤ r → ∀ x, Expected (Q r) x ↔ x=(M r).v :=
  Occ.unique hc (p.density hc zero_le_one flo up) (p₁.density hc (le_of_lt l₁) flo₁ up₁)
    (p₂.density hc (le_of_lt l₂) flo₂ up₂) l₁ l₂ up₁ up₂ hb hl unit cut Q law

#print axioms piecewise

end Short.RI
