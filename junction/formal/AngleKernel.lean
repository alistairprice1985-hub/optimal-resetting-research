import AngleSlope
import AngleCriterion
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.Angle
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r q : R} {F P S V W x y : Jet R}
variable {a b c q r L x : R} {w : R → R} {C S A B : R → R → R}
variable {P T V W : R → Jet R}
noncomputable def cost (w : R → R) := I (I (wt w (mono 1)))
noncomputable def base (w : R → R) := I (I (wt w (mono 0)))
noncomputable def right (w : R → R) (b c : R) := cost (fun x => w (b+x)) c
noncomputable def weight (w : R → R) (b c : R) := cost w b*c+b*right w b c

structure Certificate (w : R → R) (b c a : R) : Prop where
  full : a ≤ 6*cost w 1
  vertical : a*c ≤ 6*(base w b*c+right w b c)
  cross : a*b*c ≤ 6*weight w b c

theorem fixed (hc : CompleteUnit R) (s : Speed 1 w)
    (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1) : Certificate w b c (b^2+c^2) := by
  have bb : Inside 1 b := ⟨hb,by grind⟩
  have a : (1:R)^3 ≤ 6*cost w 1 := s1 (kernel hc s) 1 (endpoint zero_le_one)
  have d : b^2 ≤ 2*base w b := c1 (kernel hc s) b bb
  have e : b^3 ≤ 6*cost w b := s1 (kernel hc s) b bb
  have f : c^3 ≤ 6*right w b c :=
    s1 (kernel hc (suffix s hb unit)) c (endpoint (le_of_lt hl))
  rw [Semiring.one_pow] at a
  have bc := mul_nonneg hb (le_of_lt hl)
  have l := congrArg (fun t => t^2) unit
  dsimp only at l
  rw [Semiring.one_pow] at l
  have := mul_le_mul_of_nonneg_right d (le_of_lt hl)
  have := mul_le_mul_of_nonneg_right e (le_of_lt hl)
  have := mul_le_mul_of_nonneg_left f hb
  have := mul_nonneg (sq_nonneg (a:=b)) (le_of_lt hl)
  constructor
  · have x := mul_le_mul_of_nonneg_right bb.2 hb
    have y := mul_le_mul_of_nonneg_right (show c ≤ 1 by grind) (le_of_lt hl)
    grind
  · grind
  unfold weight
  grind

theorem support (ha : 0 < a) (eq : a*q=6) (l : a*(T 0).v ≤ 6*(T 0).d) :
    Supports q T := by
  unfold Supports
  apply YLow.cancel ha
  rw [←Semiring.mul_assoc,eq]
  exact l

theorem slopes (hc : CompleteUnit R) (p : Transfer 1 w C S)
    (t : Transfer c (fun x => w (b+x)) A B)
    (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1)
    (z : Matches b c C S B P T V W)
    (ha : 0 < a) (eq : a*q=6) (l : Certificate w b c a) :
    Supports q T ∧ Supports q V ∧ Supports q W := by
  have h := initial hc (show Path b c (kernel hc p.speed) (kernel hc t.speed) C S A B from
    ⟨hb,hl,unit,p.pair hc zero_lt_one,t.pair hc hl,fun _ _ => rfl⟩) z
  obtain ⟨i,j,k,m,n,u⟩ := h
  refine ⟨support ha eq ?_,support ha eq ?_,support ha eq ?_⟩
  · rw [i,j,Semiring.mul_one]; exact l.full
  · rw [k,m]; exact l.vertical
  rw [n,u,←Semiring.mul_assoc]; exact l.cross

theorem normalize (ha : 0 < a) : ∃ q, 0 ≤ q ∧ a*q=6 := by
  refine ⟨a⁻¹*6,mul_nonneg (le_of_lt (inv_pos_iff.mpr ha)) (by grind),?_⟩
  rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by grind)]
  grind

theorem cap {K : R} (ha : 0 < a) (eq : a*q=6)
    (u : 9*K*L^2 ≤ 4*a) : 3*q*K*L^2 ≤ 8 := by
  apply YLow.cancel ha
  have t : a*(3*q*K*L^2)=3*(a*q)*K*L^2 := by grind
  rw [t,eq]
  grind

#print axioms fixed
#print axioms slopes
end Short.Angle
