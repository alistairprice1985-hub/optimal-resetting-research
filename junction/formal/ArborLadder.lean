import ArborSmooth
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

theorem extract (b : 0<B) (l : 0<x)
    (p : ∀ t, x≤2*(x+t) → 0≤F (x+t)-F x-g x*t ∧ F (x+t)-F x-g x*t≤B*t^2) :
    ∃ d : R, 0<d ∧ ∃ u : Fn R, Bdd u ∧
    ∀ t, -d<t → t<d → F (x+t)=F x+t*(g x+t*u 0 t) := by
  classical
  obtain ⟨d,w,q,_⟩ := smaller (show 0<x*(2:R)⁻¹ by exact mul_pos l (inv_pos_iff.mpr (by grind))) l
  have z := Field.mul_inv_cancel (show (2:R)≠0 by grind)
  have := congrArg (fun y => x*y) z
  have r : ∀ t, ∃ j, 0≤j ∧ j≤B ∧ (-d<t → t<d → F (x+t)=F x+t*(g x+t*j)) := by
    intro t
    by_cases e : t=0
    · exact ⟨0,le_refl _,le_of_lt b,by subst t; intros; grind⟩
    by_cases h : -d<t
    · obtain ⟨p1,p2⟩ := p t (by grind)
      have k : 0<t^2 := by
        by_cases m : 0<t
        · exact Moments.power_pos m _
        have y := mul_pos (show 0< -t by grind) (show 0< -t by grind)
        grind
      let J := (F (x+t)-F x-g x*t)*(t^2)⁻¹
      have e1 : J*t^2=F (x+t)-F x-g x*t := by
        unfold J
        rw [Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.mul_one]
      exact ⟨J,mul_nonneg p1 (le_of_lt (inv_pos_iff.mpr k)),
        (mul_le_mul_iff_of_pos_right k).mp (by rw [e1]; exact p2),by intros; grind⟩
    exact ⟨0,le_refl _,le_of_lt b,fun y => False.elim (h y)⟩
  exact ⟨d,w,fun _ t => Classical.choose (r t),⟨B,b,fun _ t _ _ _ _ =>
    ⟨le_trans (by grind : -B≤0) (Classical.choose_spec (r t)).1,(Classical.choose_spec (r t)).2.1⟩⟩,
    fun t => (Classical.choose_spec (r t)).2.2⟩

variable {W : Tree R}

def Family.moment (a : Family c b d e W) (i : Nat) (s : R) := (a.P s (i+1)).back 0

theorem Family.ladder (a : Family c b d e W) (hc : CompleteUnit R)
    (n : Nat) : Moments.Ladder a.moment n := by
  intro i _ x h
  obtain ⟨B,k,u⟩ := a.taylor hc h (i+1)
  have j := ((a.series x h).eqn 0).back.length
  apply extract k h
  intro t e
  obtain ⟨p,q⟩ := u t e
  have m := p.2.2.1 0 ⟨le_refl _,j⟩
  have o := q.2.2.1 0 ⟨le_refl _,j⟩
  dsimp only [cap,dist,remT,remainder,Family.moment] at m o ⊢
  grind

#print axioms Family.ladder

end Arbor
