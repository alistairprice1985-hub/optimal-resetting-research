import PrismCalc
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

open Moments
theorem sign (d : Der f g) (hs : 0<s) (a : 0<f s) :
    ∃ y,0<y ∧ ∀ t,s-y<t → t<s+y → 0<f t := by
  obtain ⟨r,h,v,p,q⟩ := d s hs
  obtain ⟨l,z,u⟩ := keepsign a (t:=(0:R)) (le_refl _) zero_le_one
    ((Bdd.const (g s)).add (Bdd.rate.mul p))
  obtain ⟨k,b,i,j⟩ := smaller h z
  refine ⟨k,b,?_⟩
  intro t m n
  have x := q (t-s) (by grind) (by grind)
  rw [show s+(t-s)=t by grind] at x
  rw [x]
  exact u (t-s) (by grind) (by grind)

theorem last (hc : CompleteUnit R) (hk : 1≤K) (d : Der f g)
    (lo : 2*f K⁻¹<3) (hi : ∀ t,288≤t → 3≤2*f t) :
    ∃ r,0<r ∧ 1≤K*r ∧ r≤288 ∧ 2*f r=3 ∧ ∀ s,r≤s → 3≤2*f s := by
  let B := fun x : R => x=0 ∨ (0<x ∧ 2*f x<3)
  have b : ∀ t,B t → 0≤t ∧ t≤288 := by
    intro t p
    unfold B at p
    by_cases u : 288≤t
    · have := hi t u; grind
    grind
  obtain ⟨r,h,l⟩ := High.boundedLub hc B (Or.inl rfl) (by grind) b
  have u := l 288 (fun t p => (b _ p).2)
  have k : 0<K := by grind
  have i := inv_pos_iff.mpr k
  have v := h _ (Or.inr ⟨i,lo⟩)
  have p := lt_of_lt_of_le i v
  have w := mul_le_mul_of_nonneg_left v (le_of_lt k)
  rw [Field.mul_inv_cancel (show K≠0 by grind)] at w
  have up : 2*f r≤3 := by
    by_cases z : 3<2*f r
    · obtain ⟨δ,y,m⟩ := sign (((Der.const 2).mul d).sub (Der.const 3)) p (by grind)
      obtain ⟨ε,s,a,t⟩ := smaller p y
      have j := l (r-ε) (by
        intro x q
        have e := h _ q
        unfold B at q
        by_cases e : r-ε<x
        · have := m x (by grind) (by grind); grind
        grind)
      grind
    grind
  have all : ∀ s,r≤s → 3≤2*f s := by
    intro s a
    by_cases y : 2*f s<3
    · have z := h s (Or.inr ⟨by grind,y⟩)
      have e : s=r := by grind
      subst s
      obtain ⟨δ,l,m⟩ := sign ((Der.const 3).sub ((Der.const 2).mul d)) p (by grind)
      obtain ⟨ε,g,i,j⟩ := smaller l l
      have := m (r+ε) (by grind) (by grind)
      have := h (r+ε) (Or.inr ⟨by grind,by grind⟩)
      grind
    grind
  exact ⟨r,p,w,u,le_antisymm up (all _ (le_refl _)),all⟩

end Prism
