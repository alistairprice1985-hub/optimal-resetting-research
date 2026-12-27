import PrismWave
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

variable {H J h₁ j₁' : R → R}

theorem diagonal (p : Wave L r ρ a b F f) (q : Wave L s ρ a b G g)
    (u : Back L r ρ H h₁) (v : Back L s ρ J j₁')
    (hc : CompleteUnit R) (h : Density L ρ) (l : r≤s)
    (i : Inside L x) : F L * (G x*J x) ≤ G L * (F x*H x) := by
  have m := down (cross hc q.ode p.ode) hc (le_refl _) i.1 i.2 (a:=0) (fun z a b =>
    mul_nonneg (mul_nonneg (mul_nonneg (by grind)
      (le_trans zero_le_one (h.floor _ ⟨a,le_trans b i.2⟩)))
        (q.sign _ ⟨a,le_trans b i.2⟩)) (p.sign _ ⟨a,le_trans b i.2⟩))
  have n := down (cross hc v.ode u.ode) hc i.1 i.2 (le_refl _) (a:=0) (fun z a b =>
    mul_nonneg (mul_nonneg (mul_nonneg (by grind)
      (le_trans zero_le_one (h.floor _ ⟨le_trans i.1 a,b⟩)))
        (v.sign _ ⟨le_trans i.1 a,b⟩)) (u.sign _ ⟨le_trans i.1 a,b⟩))
  unfold wr at m n
  rw [p.slope,p.value,q.slope,q.value] at m
  rw [v.value,u.value] at n
  have e := mul_nonneg (show 0≤g x*F x-G x*f x by grind)
    (mul_nonneg (v.sign _ i) (u.sign _ i))
  have k := mul_nonneg (show 0≤J x*h₁ x-j₁' x*H x by grind)
    (mul_nonneg (p.sign _ i) (q.sign _ i))
  rw [←invariant hc p u i,←invariant hc q v i]
  unfold wr
  grind

end Prism
