import VolDarboux
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Vol
open Short.Taylor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {f g F : R → R} {x y z t s A B : R}

theorem localBound (p : D f g) (hx : 0 ≤ x) :
    ∃ s K : R, 0 < s ∧ 0 < K ∧ ∀ h, 0 ≤ h → h < s →
      ∀ y, 0 ≤ y → x-h ≤ y → y ≤ x+h → f x-h*K ≤ f y ∧ f y ≤ f x+h*K := by
  obtain ⟨a,b,u,d,e⟩ := p.jet x hx
  obtain ⟨K,z,t⟩ := (Bdd.const (g x)).add (Bdd.rate.mul d)
  obtain ⟨s,v,l,r⟩ := smaller b (zero_lt_one (R:=R))
  refine ⟨s,K,v,z,?_⟩
  intro h _ i y hy k j
  have e' := e (y-x) (by grind) (by grind) (by grind)
  rw [show x+(y-x)=y by grind] at e'
  obtain ⟨g1,g2⟩ := t 0 (y-x) (by grind) (by grind) (by grind) (by grind)
  have l1 := mul_le_mul_of_nonneg_right k (le_of_lt z)
  have l2 := mul_le_mul_of_nonneg_right j (le_of_lt z)
  by_cases c : 0 ≤ y-x
  · have := mul_le_mul_of_nonneg_left g1 c
    have := mul_le_mul_of_nonneg_left g2 c
    grind
  have := mul_le_mul_of_nonpos_left g1 (show y-x ≤ 0 by grind)
  have := mul_le_mul_of_nonpos_left g2 (show y-x ≤ 0 by grind)
  grind

theorem boundError (p : D f g) (d : ∀ x, 0 ≤ x → Integral f x (F x)) (hx : 0 ≤ x) :
    ∃ s K : R, 0 < s ∧ 0 < K ∧ ∀ h, -s < h → h < s → 0 ≤ x+h →
      -h^2*K ≤ F (x+h)-F x-h*f x ∧ F (x+h)-F x-h*f x ≤ h^2*K := by
  obtain ⟨s,K,v,z,l⟩ := localBound p hx
  refine ⟨s,K,v,z,?_⟩
  intro h u r t
  by_cases e : 0 ≤ h
  · have := interval (d _ hx) (d _ t) hx (by grind)
      (fun y a b => l h e r y (by grind) (by grind) b)
    grind
  have k := interval (d _ t) (d _ hx) t (by grind)
    (fun y a b => l (-h) (by grind) (by grind) y (by grind) (by grind) (by grind))
  grind

theorem fundamental (p : D f g) (d : ∀ x, 0 ≤ x → Integral f x (F x)) : D F f := by
  classical
  apply D.ofJet
  intro r hr
  obtain ⟨s,C,hs,hn,p⟩ := boundError p d hr
  let e := fun h => F (r+h)-F r-h*f r
  let w : Fn R := fun _ h => if -s < h ∧ h < s ∧ 0 ≤ r+h then (h^2)⁻¹*e h else 0
  have eq (h : R) (h0 : h ≠ 0) : h^2*((h^2)⁻¹*e h) = e h := by
    have a := Field.inv_mul_cancel (a:=h) h0
    have t : h^2 ≠ 0 := by
      have l := congrArg (fun x => x^2) a
      dsimp only at l
      intro z
      have v : h^2*(h⁻¹)^2 = 1 := by grind
      rw [z] at v; grind
    have := Field.inv_mul_cancel (a:=h^2) t
    rw [←Semiring.mul_assoc]
    grind
  refine ⟨s,hs,w,?_,?_⟩
  · refine ⟨1+C,by grind,?_⟩
    intro a h _ _ _ _
    unfold w
    split
    · next l =>
      by_cases t : h=0
      · subst h; unfold e; grind
      have hs : 0 < h^2 := by
        by_cases u : 0 < h
        · have := mul_pos u u; grind
        have d : h < 0 := by grind
        have := mul_pos_of_neg_of_neg d d; grind
      have b := eq h t
      have := p h l.1 l.2.1 l.2.2
      constructor <;> apply YLow.cancel hs <;> unfold e at * <;> grind
    · grind
  intro h u v hx
  unfold w
  rw [if_pos (show -s < h ∧ h < s ∧ 0 ≤ r+h from ⟨u,v,hx⟩)]
  by_cases t : h=0
  · subst h; grind
  have := eq h t
  unfold e at *
  grind

def Regular (f : R → R) := ∃ g, D f g

open Classical in
noncomputable def I (f : R → R) (x : R) :=
  if h : ∃ A, Integral f x A then Classical.choose h else 0

theorem ftc (hc : CompleteUnit R) (p : Regular f) : I f 0=0 ∧ D (I f) f := by
  obtain ⟨g,h⟩ := p
  have a (x : R) (hx : 0 ≤ x) : Integral f x (I f x) := by
    unfold I
    have l := integralExists hc h hx
    rw [dif_pos l]
    exact Classical.choose_spec l
  exact ⟨(a 0 (le_refl _)).zero,fundamental h a⟩

#print axioms ftc
end Short.Vol
