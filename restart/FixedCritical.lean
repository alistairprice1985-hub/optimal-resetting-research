import FixedMean
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper Mixture Critical
namespace Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {d m n : Nat} {B C D a x y : R} {p q f g : R → R}
open FirstStep Transient Degree
variable {δ A r t : R}
variable {u : Nat → R} {e w : R} {xs : List R}

def positiveFactor (f q : R → R) (x : R) := (1+x*q x)/(bot f x*bot f x)

theorem stationary (s : Solution xs w e) (b : 4*((xs.length:R)+1)*w < 1)
    (l : 0 ≤ x) (h : x ≤ 1) :
    0 < positiveFactor s.f s.q x ∧
    HasDerivative (compact s.f) x
      (e*(1+e)*roots xs x*positiveFactor s.f s.q x) := by
  have a := (positive s.size b l h).2
  have k := s.small x l h
  have z := mul_le_mul_of_nonneg_left k.1 l
  constructor
  · rw [positiveFactor,Field.div_eq_mul_inv]
    exact mul_pos (by grind) (inv_pos_iff.mpr (mul_pos a a))
  · have u := compactDeriv (asExpr s.size) a
    rw [s.eq x l h,Field.div_eq_mul_inv] at u
    rw [positiveFactor,Field.div_eq_mul_inv]
    have eq : e*(1+e)*roots xs x*((1+x*s.q x)*(bot s.f x*bot s.f x)⁻¹) =
      e*(1+e)*roots xs x*(1+x*s.q x)*(bot s.f x*bot s.f x)⁻¹ := by grind
    rw [eq]; exact u

theorem stationaryIff (s : Solution xs w e) (b : 4*((xs.length:R)+1)*w < 1)
    (u : Nodes xs) (ep : 0 < 1+e) (ne : e ≠ 0) (l : 0 ≤ x) (h : x ≤ 1) :
    e*(1+e)*roots xs x*positiveFactor s.f s.q x = 0 ↔ x ∈ xs := by
  have p := (stationary s b l h).1
  rw [← rootEq u]
  constructor
  · intro z
    have k : positiveFactor s.f s.q x*(e*((1+e)*roots xs x)) = 0 := by grind
    exact Minimal.cancel (show 1+e ≠ 0 by grind) (Minimal.cancel ne
      (Minimal.cancel (show positiveFactor s.f s.q x ≠ 0 by grind) k))
  · intro z; rw [z]; grind

/-- The coordinate t=1-1/(2+r) compactifies all nonnegative rates, with
t=1 for infinity. The formula for the derivative includes every repeated factor.
The chain has strictly positive direct transitions between all distinct states. -/
theorem prescription (hc : CompleteUnit R) (n : Nat) :
    ∃ δ : R, Safe (n+1) δ ∧ (states (n+1)).length=n+2 ∧
      (∀ i j, i ≠ j → H (n+1) δ i j 0 < 0) ∧
      ∀ A : R, 0 < A → ∃ ρ : R, 0 < ρ ∧
      ∀ xs : List R, xs.length=n → Nodes xs →
      ∀ e : R, -ρ ≤ e → e ≤ ρ → e ≠ 0 →
      ∃ u f q, Near (n+1) u A ∧
        FiniteChain.Physical (H (n+1) δ) (states (n+1)) (fun i _ => u i) 0 ∧
        Response (n+1) δ u f ∧ f 0=e ∧ Expr f ∧ Expr q ∧
        (∀ r, 0 ≤ r → mean (n+1) δ u r=compact f (chart r)) ∧
        (∀ x, 0 ≤ x → x ≤ 1 →
          0 < bot f x ∧ 0 < positiveFactor f q x ∧
          HasDerivative (compact f) x (e*(1+e)*roots xs x*positiveFactor f q x) ∧
          (e*(1+e)*roots xs x*positiveFactor f q x=0 ↔ x ∈ xs)) := by
  obtain ⟨δ,h⟩ := safeExists (R:=R) (n+1)
  refine ⟨δ,h,size _,fun _ _ ne => strict h _ ne,?_⟩
  intro A ap
  obtain ⟨w,wp,sw,g⟩ := realize h ap
  obtain ⟨ρ,rp,rh,k⟩ := uniform hc n wp sw
  refine ⟨ρ,rp,?_⟩
  intro xs len nd e l r ne
  obtain ⟨s⟩ := k xs len nd e l r
  obtain ⟨u,m,v⟩ := g _ (len ▸ s.size)
  rw [←len] at sw
  refine ⟨u,s.f,s.q,m,physical h u m.pos,v,s.anchor,asExpr s.size,s.qpoly,?_,?_⟩
  · intro r hr
    have b := chartInfo hr
    exact responseMean h m v hr (positive s.size sw (t:=chart r) (by grind) (by grind)).2
  · intro x xl xu
    have j := stationary s sw xl xu
    exact ⟨(positive s.size sw xl xu).2,j.1,j.2,stationaryIff s sw nd (by grind) ne xl xu⟩

#print axioms prescription
end Fixed
