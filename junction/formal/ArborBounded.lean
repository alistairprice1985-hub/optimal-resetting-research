import ArborPeak
import ArborQuartic
import DiskPartition
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
namespace Arbor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

theorem Trial.choose (a : Trial t s ρ h g) (hc : CompleteUnit R)
    (l : t≤L) (q : h 0=0) (p : Inside t y) (z : 0<h y)
    (u : h t=0 ∨ (t=L ∧ g t=0)) :
    ∃ X, X≤t ∧ Peak L s ρ X := by
  obtain ⟨X,i,m⟩ := attain (a.position.scale hc (-1)) hc (le_trans p.1 p.2)
  have k : ∀ x, Inside t x → h x≤h X := by
    intro x ix
    have j := m x ix
    grind
  have v := lt_of_lt_of_le z (k y p)
  have w : 0<X := by have := i.1; grind
  exact ⟨X,i.2,⟨w,le_trans i.2 l⟩,t,h,g,i.2,l,a,q,v,k,u⟩

theorem parNN (p : Inside t x) : 0≤par t x :=
  mul_nonneg p.1 (show 0≤t-x by have := p.2; grind)

theorem cutPeak (hc : CompleteUnit R) (hs : 0<s)
    (r : ∀ x, Inside L x → 1≤ρ x) (p : 0<t) (q : t≤L) (j : 12≤s*t^2) :
    ∃ X, X≤t ∧ Peak L s ρ X := by
  obtain ⟨m,n⟩ := primitiveBump hc t
  have a : Trial t s ρ (bump t) (tangent t) := by
    refine ⟨m,?_,_,n,?_⟩
    · intro x i
      have := parNN i
      exact mul_nonneg this (by have := sq_nonneg (a:=t); grind)
    intro x i
    have u := parNN i
    have k := r x ⟨i.1,le_trans i.2 q⟩
    have d := mul_nonneg (le_of_lt hs) (show 0≤ρ x-1 by grind)
    have v := mul_nonneg d (sq_nonneg (a:=t))
    have z := mul_nonneg (mul_nonneg (le_of_lt hs) (le_trans zero_le_one k)) u
    have w := mul_nonneg (show 0≤s*ρ x*(t^2+par t x)-12 by grind) u
    unfold bump
    grind
  obtain ⟨y,f,g,_⟩ := smaller p p
  have y1 : 0 < par t y := mul_pos f (show 0<t-y by grind)
  exact a.choose hc q (by unfold bump par; grind) ⟨le_of_lt f,le_of_lt g⟩
    (mul_pos y1 (by have := sq_nonneg (a:=t); grind)) (Or.inl (by unfold bump par; grind))

def Mode (L s : R) (ρ : R → R) :=
  ∃ μ h g y, μ≤s ∧ Pr L h g ∧ Pr L g (fun x => -(μ*ρ x*h x)) ∧
    Nonneg L h ∧ h 0=0 ∧ g L=0 ∧ Inside L y ∧ 0<h y

theorem Mode.peak (h : Mode L s ρ) (hc : CompleteUnit R) (hs : 0<s)
    (r : ∀ x, Inside L x → 1≤ρ x) : ∃ X, Peak L s ρ X ∧ s*X^2≤16 := by
  obtain ⟨μ,f,g,y,j,v,u,d,i,w,l,k⟩ := h
  have p := le_trans l.1 l.2
  by_cases b : s*L^2 ≤ 16
  · have a : Trial L s ρ f g := by
      refine ⟨v,d,_,u,?_⟩
      intro x ix
      have := mul_le_mul_of_nonneg_right j
        (mul_nonneg (le_trans zero_le_one (r _ ix)) (d _ ix))
      grind
    obtain ⟨X,e,f⟩ := a.choose hc (le_refl _) i l k (Or.inr ⟨rfl,w⟩)
    have := mul_le_mul_of_nonneg_left (Moments.pow_le f.inside.1 e 2) (le_of_lt hs)
    exact ⟨X,f,by grind⟩
  have z := inv_pos_iff.mpr hs
  have m := Field.mul_inv_cancel (show s≠0 by grind)
  obtain ⟨t,e,u⟩ := DiskProof.positiveRoot hc (show 0<16*s⁻¹ by grind)
  have g1 : s*t^2=16 := by rw [u,←Semiring.mul_assoc,CommSemiring.mul_comm s,Semiring.mul_assoc,m]; grind
  have g2 : t≤L := by
    by_cases a : L<t
    · have := mul_pos hs (mul_pos (show 0<t-L by grind) (show 0<t+L by grind))
      grind
    grind
  obtain ⟨X,e1,t1⟩ := cutPeak hc hs r e g2 (by grind)
  have := mul_le_mul_of_nonneg_left (Moments.pow_le t1.inside.1 e1 2) (le_of_lt hs)
  exact ⟨X,t1,by grind⟩

#print axioms Mode.peak

end Arbor
