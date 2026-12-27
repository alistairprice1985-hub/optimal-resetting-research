import TaperNodes
import BrouwerBall
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ U V : Nat → R}
variable {Ω : (Nat → R) → Prop} {φ ψ : (Nat → R) → R → R} {W : (Nat → R) → R}
open Brouwer (Scalar ContinuousOn Supported Near)


def Deck (m : Nat) (b : R) (U : Nat → R) := stop m U ∧ Edge U 0 b

noncomputable def peak : Nat → (Nat → R) → R
| 0,U => norm (U 0-0)
| m+1,U => Brouwer.top (peak m U) (norm (U (m+1)-U m))

theorem norm_cont (h : Scalar m Ω W) : Scalar m Ω (fun U => norm (W U)) := by
  have e (x : R) : norm x=Brouwer.top x (-x) := by
    unfold Brouwer.top
    by_cases p : 0≤x
    · rw [normPos p]; grind
    rw [normNeg (by grind)]; grind
  simp only [e]; exact h.topC h.neg

theorem supported_coord (i : Nat) : Scalar m (Supported m) (fun U : Nat → R => U i) := by
  by_cases j : i<m
  · exact Scalar.coord i j
  intro X h e p
  refine ⟨e,p,?_⟩
  intro Y k _
  have := h i (by omega); have := k i (by omega); grind

theorem peak_cont (k m : Nat) : Scalar m (Supported m) (peak k (R:=R)) := by
  induction k with
  | zero => exact norm_cont ((supported_coord _).sub (Scalar.const _))
  | succ k ih => exact ih.topC (norm_cont ((supported_coord _).sub (supported_coord _)))

theorem peak_bound (k : Nat) :
    peak k U≤b ↔ norm (U 0-0)≤b ∧ ∀ i, i<k → norm (U (i+1)-U i)≤b := by
  induction k with
  | zero => exact ⟨fun h => ⟨h,by intro i j; omega⟩,fun h => h.1⟩
  | succ k ih =>
    have q : peak (k+1) U≤b ↔ peak k U≤b ∧ norm (U (k+1)-U k)≤b := by
      rw [peak]; unfold Brouwer.top; grind
    rw [q,ih]
    constructor
    · rintro ⟨⟨a,u⟩,t⟩
      refine ⟨a,?_⟩; intro i j
      by_cases h : i=k
      · subst i; exact t
      exact u i (by omega)
    exact fun h => ⟨⟨h.1,fun i j => h.2 i (by omega)⟩,h.2 _ (by omega)⟩

theorem deck_eq (m : Nat) (b : R) : Deck m b=Brouwer.Ball m (peak m) b := by
  funext U; apply propext
  constructor
  · rintro ⟨s,l⟩
    exact ⟨s,(peak_bound _).mpr ⟨l.init,fun i _ => l.diff i⟩⟩
  rintro ⟨s,l⟩
  obtain ⟨t,v⟩ := (peak_bound _).mp l
  refine ⟨s,⟨t,?_⟩⟩; intro i
  by_cases j : i<m
  · exact v i j
  rw [s _ (show m≤i+1 by omega),s _ (by omega)]
  have := normNN (U 0-0)
  rw [normPos (by grind)]; grind

theorem top_scale (u : 0≤t) (a b : R) :
    Brouwer.top (t*a) (t*b)=t*Brouwer.top a b := by
  by_cases p : a≤b
  · have := mul_le_mul_of_nonneg_left p u
    simp only [Brouwer.top,if_pos p,if_pos this]
  have := mul_le_mul_of_nonneg_left (show b≤a by grind) u
  simp only [Brouwer.top,if_neg p]; grind

theorem peak_scale (u : 0≤t) (m : Nat) (U : Nat → R) :
    peak m (fun i => t*U i)=t*peak m U := by
  induction m with
  | zero =>
    rw [peak,peak,show t*U 0-0=t*(U 0-0) by grind,normMul,normPos u]
  | succ m ih =>
    rw [peak,peak,ih,show t*U (m+1)-t*U m=t*(U (m+1)-U m) by grind,normMul,normPos u,
      top_scale u]

theorem Edge.bound (h : Edge U 0 b) (i : Nat) : norm (U i)≤((i:R)+1)*b := by
  induction i with
  | zero =>
    have := h.init
    rw [show U 0-0=U 0 by grind] at this
    rw [Semiring.natCast_zero]; grind
  | succ i ih =>
    have t := le_trans (triangle (U (i+1)-U i) (U i)) (plus (h.diff i) ih)
    rw [show U (i+1)-U i+U i=U (i+1) by grind] at t
    rw [Semiring.natCast_succ]; grind

theorem deck_bound (m : Nat) (u : 0<b) : Brouwer.Bounded m (Deck m b) := by
  refine ⟨((m:R)+1)*b,mul_pos (by have := cast_nn (R:=R) m; grind) u,?_⟩
  intro U h i j
  have w : (i:R) ≤ (m:R) := by
    have l : i≤m := by omega
    clear h j
    induction l with
    | refl => exact le_refl _
    | step _ k => rw [Semiring.natCast_succ]; grind
  have := mul_le_mul_of_nonneg_right w (le_of_lt u)
  have := h.2.bound i; have := normSides (U i); grind

theorem deck_fixed (hc : CompleteUnit R) (u : 0<b) {G : (Nat → R) → Nat → R}
    (ct : ContinuousOn m (Deck m b) G) (maps : ∀ U, Deck m b U → Deck m b (G U)) :
    ∃ U, Deck m b U ∧ G U=U := by
  have bd := deck_bound m u
  rw [deck_eq] at bd ct maps ⊢
  exact Brouwer.ball hc u (peak_cont m m)
    (by intro X _ t tp _; rw [peak_scale tp]; exact le_refl _) bd ct maps

#print axioms deck_fixed
end Optical.Taper
