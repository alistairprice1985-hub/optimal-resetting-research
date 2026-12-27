import BarrierCapArm
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Vol Short.RI YLow Moments
namespace BarrierCap
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z r s t u v A B K L M q ε : R} {n k i j : Nat}
variable {f g h w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {P S V W X Y : R → Jet R}
theorem expanded (P S V W X Y : R→Jet R) (r : R) :
    val (profile P S V W X Y) r =
    (P r).v+(V r).v*(Y r).v+((S r).v+(W r).v*r*(Y r).v)*(X r).v := by
  simp only [val,profile,mean,add,YLow.interval,times,junction,rate]; grind

theorem pref (p : PathMean P) (i : 0≤r) : 0≤(P r).v := by
  have := p.growing r i; grind

theorem freeze (p : PathMean P) (s : PathFactor S) (v : PathFactor V) (w : PathFactor W)
    (x : Bound X A) (y : Response Y) (nn : 0≤A) (i : 0≤r) (j : r≤z) :
    val (profile P S V W X Y) r≤val (profile P S V W (frozen (X 0).v) Y) r ∧
    val (profile P S V W (frozen (X 0).v) Y) r≤(1+z*A)*val (profile P S V W X Y) r := by
  rw [expanded,expanded]
  have l := (y.tail r i).nn
  have a := pref p i
  have u := mul_nonneg (v.signs _ i).1 l
  have t := mul_nonneg (mul_nonneg (w.signs _ i).1 i) l
  have e := (s.signs _ i).1
  have g : 0≤(S r).v+(W r).v*r*(Y r).v := by grind
  obtain ⟨i₁,i₂⟩ := x.capped r i
  have h₁ := mul_le_mul_of_nonneg_left i₁ g
  have h₂ := mul_le_mul_of_nonneg_left i₂ g
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right j nn)
     (mul_nonneg g (x.response.tail _ i).nn)
  have h₄ := mul_nonneg (mul_nonneg (le_trans i j) nn) (show 0≤(P r).v+(V r).v*(Y r).v by grind)
  simp only [frozen];constructor <;> grind

theorem shortBarrier (hc : CompleteUnit R) (p : PathMean P) (s : PathFactor S)
    (v : PathFactor V) (w : PathFactor W) (vp : ∀ r, 0≤r → 0<(V r).v)
    (a : Bound X A) (b : Response Y) (nn : 0≤A)
    (l : 0<x) (j : x<y) (k : y<z)
    (m₁ : val (profile P S V W X Y) x=M) (m₂ : val (profile P S V W X Y) z=M)
    (m₃ : (1+ε)*M≤val (profile P S V W X Y) y) (mp : 0<M) : ε≤A*z := by
  have i := le_of_lt l
  have q := noPeak hc p s v w vp (cold a.pos) b (by simp only [frozen];have := a.pos;grind) i j k
  have u := (freeze p s v w a b nn i (show x≤z by grind)).2
  have t := (freeze p s v w a b nn (show 0≤y by grind) (le_of_lt k)).1
  have r := (freeze p s v w a b nn (show 0≤z by grind) (le_refl _)).2
  rw [m₁] at u
  rw [m₂] at r
  apply (mul_le_mul_iff_of_pos_right mp).mp
  grind
end BarrierCap
