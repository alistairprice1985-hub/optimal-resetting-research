import ArborContact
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

variable {m₀ m₁ : Matrix R}

theorem Hom.nonnegative (p : Hom L s ρ F f) (hc : CompleteUnit R)
    (h : Density L ρ) (l : 0<L) (hs : 0<s) (u : 0≤F 0) (v : 0≤F L) :
    Nonneg L F := by
  have t : Edge L F f := by
    refine ⟨le_of_lt l,p.value,_,s,p.deriv,hs,?_⟩
    intro x i y
    have := mul_nonneg (mul_nonneg (le_of_lt hs)
      (show 0≤ρ x-1 by have := h.floor _ i; grind)) (show 0≤ -F x by grind)
    grind
  exact (t.start hc (fun _ => by grind)).2 u

theorem compareS (p : Basis L s ρ m₀) (q : Basis L t ρ m₁)
    (hc : CompleteUnit R) (h : Density L ρ) (l : 0<L) (hs : 0<s) (v : s<t) :
    m₀.S≤m₁.S := by
  obtain ⟨F,f,e,j,_,_⟩ := contact p hc h l hs .left
  have a : F 0=1 ∧ F L=0 := j
  obtain ⟨G,g,u,w,x,d,_⟩ := q.second
  have r := e.nonnegative hc h l hs (by rw [a.1]; exact zero_le_one) (by rw [a.2]; exact le_refl _)
  have b := u.nonnegative hc h l (lt_trans hs v) (by rw [w]; exact le_refl _)
    (by rw [d]; exact q.signs.2.1)
  have k := (e.value.product u.deriv hc).minus (e.deriv.product u.value hc) hc
  have z := down k hc (le_refl _) (le_of_lt l) (le_refl _) (a:=0)
    (fun x i z => by
      have y : Inside L x := ⟨i,z⟩
      have := mul_nonneg (mul_nonneg (show 0≤t-s by grind) (le_trans zero_le_one (h.floor x y)))
        (mul_nonneg (r x y) (b x y))
      unfold flux
      grind)
  rw [a.1,a.2,w,x,d] at z
  have y := (p.path e hc).1
  rw [a.1,a.2] at y
  have r1 : 0< -f L := by
    by_cases k : 0< -f L
    · exact k
    have := mul_nonneg p.signs.2.1 (show 0≤f L by grind)
    grind
  apply (mul_le_mul_iff_of_pos_left r1).mp
  grind

theorem upSlope (p : Moments.Der f g) (hs : 0<s)
    (q : ∀ t, s<t → f s≤f t) : 0≤g s := by
  by_cases a : g s<0
  · obtain ⟨δ,k,U,⟨B,b,u⟩,m⟩ := p s hs
    obtain ⟨e,j,l,i⟩ := smaller k (zero_lt_one (R:=R))
    obtain ⟨y,t,v,w⟩ := smaller j (mul_pos (show 0< -g s by grind) (inv_pos_iff.mpr b))
    have h := (lt_mul_inv_iff_mul_lt _ _ b).mp w
    have := mul_le_mul_of_nonneg_left (u 0 y (le_refl _) zero_le_one (by grind) (by grind)).2
      (le_of_lt t)
    have := mul_neg_of_pos_of_neg t (show g s+y*U 0 y<0 by grind)
    have := m y (by grind) (by grind)
    have := q (s+y) (by grind)
    grind
  grind

#print axioms compareS

end Arbor
