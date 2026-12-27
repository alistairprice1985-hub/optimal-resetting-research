import MomentsCurvature
import Low
open Upper YLow
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace Moments
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

variable {n p : Nat} {m g : Nat → R → R} {b K c L : R} {x : Nat → R}

/-- Local transfer and path/arm estimates on the range of small rates.
    b is the rate endpoint here. m j denotes (-1)^j M^(j)/j!. -/
def LowData (m : Nat → R → R) (b K c : R) :=
  ∀ r, 0 < r → r ≤ b →
    Regime K r c ∧ ∃ P S V W x y : Jet R, Path K c P S V W ∧ Arm K r x ∧ Arm K r y ∧
      mean r P S V W x y = ⟨m 0 r, -m 1 r, 2*m 2 r⟩

theorem pointwise (d : LowData m b K c) {r : R} (pos : 0 < r) (endp : r ≤ b)
    (z : m 1 r = 0) :
    m 0 r ≤ 4000*K ∧ (m 2 r ≤ 0 → 1 ≤ 1000000000000*c*K^3) := by
  obtain ⟨a,P,S,V,W,u,v,l,s,t,e⟩ := d r pos endp
  obtain ⟨_,_,_,w,h⟩ := YLow.low a l s t (by rw [e]; dsimp; grind)
  rw [e] at w h
  exact ⟨w,fun k => (h (by dsimp; grind)).2⟩

theorem size_bound (k : 1 ≤ K) (s : L*L ≤ 512000*K) : L ≤ 1023*K := by
  by_cases e : 1023*K < L
  · have t := mul_le_mul_of_nonneg_right k (show 0 ≤ K by grind)
    have u := mul_lt_mul_of_pos_right e (show 0 < 1023*K by grind)
    have v := mul_lt_mul_of_pos_left e (show 0 < L by grind)
    grind
  grind

/-- A survival lower bound c/(1+L) exp(-bt) at b=1/(32000K)
    implies this bound by the normalized Laplace moment integral.
    The integral comparison itself is an analytic input. -/
def SurvivalMoment (g : Nat → R → R) (n : Nat) (b K c L : R) :=
  c*(16000*K)^(n+1) ≤ (1+L)*g n b

theorem lower (k : 1 ≤ K) (len : 1 ≤ 1000000000000*c*K^3)
    (tail : SurvivalMoment g n b K c L) : Tail g n b (4000*K) K L := by
  have a := power_pos (show 0 < K by grind) 3
  have v := mul_pos (show (0:R) < 1000000000000 by grind) a
  have p := power_pos (show 0 < 16000*K by grind) (n+1)
  have t := mul_le_mul_of_nonneg_right len (show 0 ≤ (16000*K)^(n+1) by grind)
  unfold SurvivalMoment at tail
  have w := mul_le_mul_of_nonneg_left tail (show 0 ≤ 1000000000000*K^3 by grind)
  unfold Tail
  rw [show 4*(4000*K)=16000*K by grind]
  grind

theorem initial (h : Renewal m g) {y : R} (p : 0 < y)
    (q : 0 < 1-y*g 0 y) (sg : 0 ≤ g 0 y) : g 0 y ≤ m 0 y := by
  have e := h y p
  have z : 0 ≤ m 0 y := by
    apply (mul_le_mul_iff_of_pos_right q).mp
    grind
  have := mul_nonneg z (mul_nonneg (show 0 ≤ y by grind) sg)
  grind

/-- Combined low-rate theorem. The normalizations m,g are successive
    signed coefficients of the mean and integrated survival transform.
    The comparison in SurvivalMoment is required only at the final order.
    K ≤ 2^p gives at most 2p+24 critical points counted with multiplicity. -/
theorem lowCount (hc : CompleteUnit R) (k : 1 ≤ K) (hp : K ≤ (2:R)^p)
    (l : 0 ≤ L) (s : L*L ≤ 512000*K)
    (d : Ladder g (n+1)) (e : Ladder m n)
    (sg : ∀ j, j ≤ n+1 → ∀ r, 0 < r → r ≤ b → 0 ≤ g j r)
    (renew : Renewal m g) (hitPos : ∀ r, 0 < r → r ≤ b → 0 < 1-r*g 0 r)
    (jet : LowData m b K c) (tail : SurvivalMoment g n b K c L)
    (roots : Roots (Stationary m) n b x) : n ≤ 2*p+24 := by
  by_cases hn : 2 ≤ n
  · obtain ⟨y,a,z,f,u⟩ := stationaryPoint hc e roots hn
    have len := (pointwise jet a z f).2 u
    obtain ⟨v,w⟩ := roots.range 0 (by omega)
    have upperM := (pointwise jet v w (roots.zero (i:=0) (by omega))).1
    have init := le_trans (initial renew v (hitPos _ v w) (sg 0 (by omega) _ v w)) upperM
    have g' : Ladder g n := fun i hi => d i (by omega)
    exact count hc d sg (transfer e g' renew roots) init (by grind)
      k l (size_bound k s) hp (fun _ => lower k len tail)
  omega

#print axioms lowCount

/-- Instantiate the pointwise estimates directly from the geometric
    majorants and spectral and spatial tests in LowSeries and LowArm. -/
theorem lowDataFromTests
    (h : ∀ r, 0 < r → r ≤ b →
      Regime K r c ∧ ∃ (a : R) (P S Cₐ Sₐ Sc u v : Jet R),
        a ≤ 1 ∧ Offset K P ∧ Segment K 1 S ∧ Segment K 1 Cₐ ∧
        Segment K a Sₐ ∧ Segment K c Sc ∧
        Spectral r u ∧ Spatial K u ∧ Spectral r v ∧ Spatial K v ∧
        mean r P S (times Cₐ Sc) (times Sₐ Sc) u v = ⟨m 0 r, -m 1 r, 2*m 2 r⟩) :
    LowData m b K c := by
  intro r hr hrb
  obtain ⟨k,a,P,S,Cₐ,Sₐ,Sc,u,v,ha,o,s,t,w,y,z,j,a',b',eq⟩ := h r hr hrb
  exact ⟨k,P,S,times Cₐ Sc,times Sₐ Sc,u,v,pathFromSeries k.nn ha o s t w y,
    armFromData k.nn hr z j,armFromData k.nn hr a' b',eq⟩

/-- I i is the integral against t^i exp(-bt)/i!, q the survival
    function and e(t) = exp(-bt). The two scalar identities for e
    are the base integral and its integration-by-parts recurrence.
    Only positivity and scaling on these two functions are used. -/
theorem fromSurvival {I : Nat → (R → R) → R} {q e : R → R}
    (endp : 32000*K*b = 1) (bound : ∀ t, 0 ≤ t → c*e t ≤ (1+L)*q t)
    (pos : ∀ f h, (∀ t, 0 ≤ t → f t ≤ h t) → I n f ≤ I n h)
    (scale : ∀ (t : R) f, I n (fun y => t*f y) = t*I n f)
    (value : I n q = g n b) (base : 2*b*I 0 e = 1)
    (rec : ∀ j, j < n → 2*b*I (j+1) e = I j e) :
    SurvivalMoment g n b K c L := by
  have inv : 16000*K*(2*b) = 1 := by grind
  have aux : ∀ j, j ≤ n → I j e = (16000*K)^(j+1) := by
    intro j
    induction j with
    | zero =>
      intro
      have a := congrArg (fun x => 16000*K*x) base
      have y := congrArg (fun x => x*I 0 e) inv
      rw [Semiring.pow_succ,Semiring.pow_zero]
      grind
    | succ j ih =>
      intro hj
      have a := congrArg (fun x => 16000*K*x) (rec j hj)
      have y := congrArg (fun x => x*I (j+1) e) inv
      dsimp only at a
      rw [ih (by omega)] at a
      rw [Semiring.pow_succ _ (j+1)]
      grind
  have u := pos (fun y => c*e y) (fun y => (1+L)*q y) bound
  rw [scale,scale,value,aux n (by omega)] at u
  exact u

#print axioms lowDataFromTests
#print axioms fromSurvival
end Moments
