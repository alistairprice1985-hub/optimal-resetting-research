import MomentsRenewal
open Upper
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace Moments
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


theorem Der.secant {f g : R → R} {a b : R} (d : Der f g)
    (hc : CompleteUnit R) (ha : 0 < a) (ab : a < b) :
    ∃ x, a < x ∧ x < b ∧ (b-a)*g x = f b-f a := by
  have s := ((Der.const (b-a)).mul (d.sub (Der.const (f a)))).sub
    ((Der.const (f b-f a)).mul (Der.id.sub (Der.const a)))
  obtain ⟨x,l,r,z⟩ := s.rolle hc ha ab (by grind) (by grind)
  exact ⟨x,l,r,by grind⟩

/-- Includes the case where x is a stationary endpoint maximum. -/
theorem curvature {f g h : R → R} {a x b : R} (hc : CompleteUnit R)
    (d : Der f g) (e : Der g h) (ha : 0 < a) (ab : a < b)
    (l : a ≤ x) (r : x ≤ b) (s : g x = 0)
    (mx : ∀ y, a ≤ y → y ≤ b → f y ≤ f x) : h x ≤ 0 := by
  by_cases c : 0 < h x
  · obtain ⟨δ,hδ,u,hu,U⟩ := e x (by grind)
    obtain ⟨ε,hε,E⟩ := keepsign c (t:=(0:R)) (by grind) zero_le_one hu
    obtain ⟨t,ht,td,te⟩ := smaller hδ hε
    by_cases q : x < b
    · obtain ⟨v,hv,vt,vb⟩ := smaller ht (show 0 < b-x by grind)
      obtain ⟨z,w,k,p⟩ := d.secant hc (show 0 < x by grind) (show x < x+v by grind)
      have y := E (z-x) (by grind) (by grind)
      have m := U (z-x) (by grind) (by grind)
      rw [show x+(z-x)=z by grind,s] at m
      have pos := mul_pos (show 0 < z-x by grind) y
      have := mul_pos (show 0 < (x+v)-x by grind) (show 0 < g z by grind)
      have := mx (x+v) (by grind) (by grind)
      grind
    obtain ⟨v,hv,vt,vb⟩ := smaller ht (show 0 < x-a by grind)
    obtain ⟨z,w,k,p⟩ := d.secant hc (show 0 < x-v by grind) (show x-v < x by grind)
    have y := E (z-x) (by grind) (by grind)
    have m := U (z-x) (by grind) (by grind)
    rw [show x+(z-x)=z by grind,s] at m
    have neg := mul_neg_of_neg_of_pos (show z-x < 0 by grind) y
    have := mul_neg_of_pos_of_neg (show 0 < x-(x-v) by grind) (show g z < 0 by grind)
    have := mx (x-v) (by grind) (by grind)
    grind
  grind

theorem stationaryMax {f g h : R → R} {a b : R} (hc : CompleteUnit R)
    (d : Der f g) (e : Der g h) (ha : 0 < a) (ab : a < b)
    (sa : g a = 0) (sb : g b = 0) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ g x = 0 ∧ h x ≤ 0 := by
  have neg := (Der.const 0).sub d
  obtain ⟨x,l,r,mn⟩ := neg.minimum hc ha ab
  have sx : g x = 0 := by
    by_cases k : x = a ∨ x = b
    · grind
    have := neg.interior ha (show a < x by grind) (show x < b by grind) mn
    grind
  refine ⟨x,l,r,sx,curvature hc d e ha ab l r sx ?_⟩
  intro y lo hi
  have := mn y lo hi
  grind

theorem stationaryPoint {m : Nat → R → R} {n : Nat} {b : R} {x : Nat → R}
    (hc : CompleteUnit R) (d : Ladder m n) (r : Roots (Stationary m) n b x)
    (hn : 2 ≤ n) : ∃ y, 0 < y ∧ y ≤ b ∧ m 1 y = 0 ∧ m 2 y ≤ 0 := by
  have l : m 1 (x 0) = 0 := r.zero (i:=0) (by omega)
  have u : m 1 (x 1) = 0 := r.zero (i:=1) (by omega)
  have p := r.range 0 (by omega)
  have q := r.range 1 (by omega)
  have a := r.mono 0 1 (by omega) (by omega)
  by_cases e : x 0 = x 1
  · have t : m 2 (x 0) = 0 := r.vanish 0 1 (by omega) (by omega) e
    exact ⟨x 0,p.1,p.2,l,by grind⟩
  have h1 : Der (m 0) (fun y => -m 1 y) := by
    apply (d 0 (by omega)).eq
    intro y
    rw [Semiring.natCast_succ,Semiring.natCast_zero]
    grind
  have h2 : Der (fun y => -m 1 y) (fun y => 2*m 2 y) := by
    have z := (Der.const (-1:R)).mul (d 1 (by omega))
    have eq : (fun y => (-1:R)*m 1 y) = (fun y => -m 1 y) := by funext; grind
    rw [eq] at z
    apply z.eq
    intro y
    rw [Semiring.natCast_succ,show ((1:Nat):R)=1 by
      exact (Semiring.natCast_one (α:=R))]
    grind
  obtain ⟨y,lo,hi,s,t⟩ := stationaryMax hc h1 h2 p.1 (show x 0 < x 1 by grind)
    (by grind) (by grind)
  exact ⟨y,lt_of_lt_of_le p.1 lo,le_trans hi q.2,by grind,by grind⟩

end Moments
