import EventPaidSurvival
import EventPaidIntegral
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Transient
namespace EventPaid
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {S : R → R} {a b d t : R}

def cdf (S : R → R) (a t : R) := 1-S (a*t)

theorem Survival.race (s : Survival S) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    S ((a+b)*t) = S (a*t)*S (b*t) := by
  rw [show (a+b)*t=a*t+b*t by grind,s.add _ _ (mul_nonneg ha ht) (mul_nonneg hb ht)]

theorem Survival.fresh (s : Survival S) (ha : 0 ≤ a) (ht : 0 ≤ t) (hd : 0 ≤ d) :
    S (a*(t+d)) = S (a*t)*S (a*d) := by
  rw [show a*(t+d)=a*t+a*d by grind,s.add _ _ (mul_nonneg ha ht) (mul_nonneg ha hd)]

theorem Survival.lip (s : Survival S) (ha : 0 ≤ a) (ht : 0 ≤ t) (hd : 0 ≤ d) :
    S (a*t)-S (a*(t+d)) ≤ a*d := by
  rw [s.fresh ha ht hd]
  obtain ⟨p,q,_⟩ := s.bounds _ (mul_nonneg ha ht)
  have k := mul_nonneg ha hd
  have h := (s.bounds _ k).2.2.1
  have := mul_le_mul_of_nonneg_left h p
  have := mul_le_mul_of_nonneg_right q k
  grind

theorem Survival.monoCDF (s : Survival S) (ha : 0 ≤ a) (ht : 0 ≤ t) (hd : 0 ≤ d) :
    cdf S a t ≤ cdf S a (t+d) := by
  have := s.decreasing (mul_nonneg ha ht)
    (show a*t ≤ a*(t+d) by have := mul_nonneg ha hd; grind)
  unfold cdf; grind

theorem Survival.share (s : Survival S) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    b*(1-S (a*d))*S (b*d) ≤ a*(1-S (b*d)) := by
  have u := (s.bounds _ (mul_nonneg ha hd)).2.2.1
  obtain ⟨v,_,_,w⟩ := s.bounds _ (mul_nonneg hb hd)
  have := mul_le_mul_of_nonneg_left u (mul_nonneg hb v)
  have := mul_le_mul_of_nonneg_left w ha
  grind

theorem Survival.oneCell (s : Survival S) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 < a+b) (hd : 0 ≤ d) :
    (1-S (a*d))*S (b*d) ≤ a*(a+b)⁻¹*(1-S ((a+b)*d)) ∧
    a*(a+b)⁻¹*(1-S ((a+b)*d)) ≤ 1-S (a*d) := by
  rw [s.race ha hb hd]
  have left := s.share ha hb hd
  have right := s.share hb ha hd
  have iv := Field.inv_mul_cancel (show a+b ≠ 0 by grind)
  have cancel (x : R) : a*(a+b)⁻¹*x*(a+b)=a*x := by
    rw [show a*(a+b)⁻¹*x*(a+b) = a*x*((a+b)⁻¹*(a+b)) by grind,iv,Semiring.mul_one]
  constructor <;> apply (mul_le_mul_iff_of_pos_right hp).mp <;> rw [cancel] <;> grind

/-- For independent clocks the probability the first clock rings in
(t,t+d] before the second is bracketed by whether the second survives
the right or left endpoint. This proves the candidate for all cells. -/
theorem Survival.winner (s : Survival S) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 < a+b) :
    Bracket (cdf S a) (fun t => S (b*t))
      (fun t => a*(a+b)⁻¹*cdf S (a+b) t) := by
  constructor
  · dsimp only [cdf]; rw [show (a+b)*0=0 by grind,s.start]; grind
  intro t d ht hd
  have u := (s.bounds _ (mul_nonneg ha ht)).1
  have v := (s.bounds _ (mul_nonneg hb ht)).1
  obtain ⟨l,h⟩ := s.oneCell ha hb hp hd
  have lo := mul_le_mul_of_nonneg_left l (mul_nonneg u v)
  have hi := mul_le_mul_of_nonneg_left h (mul_nonneg u v)
  dsimp only [cdf]
  rw [s.fresh ha ht hd,s.fresh hb ht hd,s.fresh (show 0 ≤ a+b by grind) ht hd,
      s.race ha hb ht]
  constructor <;> grind

theorem Survival.winnerUnique (s : Survival S) (hc : CompleteUnit R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < a+b) {F : R → R}
    (hF : Bracket (cdf S a) (fun t => S (b*t)) F) (ht : 0 ≤ t) :
    F t = a*(a+b)⁻¹*cdf S (a+b) t :=
  hF.unique hc (s.winner ha hb hp)
    (by unfold cdf; rw [show a*0=0 by grind,s.start]; grind)
    (fun _ _ h k => s.monoCDF ha h k) hb (fun _ _ h k => s.lip hb h k) t ht

/-- Cumulative area under the survival curve, equivalently the
tail-integral definition of the expected waiting time capped at t. -/
theorem Survival.area (s : Survival S) (ha : 0 < a) :
    Bracket (fun x => x) (fun t => S (a*t)) (fun t => a⁻¹*cdf S a t) := by
  constructor
  · dsimp only [cdf]; rw [show a*0=0 by grind,s.start]; grind
  intro t d ht hd
  have k : 0 ≤ a := by grind
  have p := (s.bounds _ (mul_nonneg k ht)).1
  obtain ⟨_,_,l,h⟩ := s.bounds _ (mul_nonneg k hd)
  have lo := mul_le_mul_of_nonneg_left h p
  have hi := mul_le_mul_of_nonneg_left l p
  have iv := Field.inv_mul_cancel (show a ≠ 0 by grind)
  dsimp only [cdf]
  rw [s.fresh k ht hd]
  have cancel (x y : R) : (a⁻¹*x-a⁻¹*y)*a=x-y := by
    rw [show (a⁻¹*x-a⁻¹*y)*a=(a⁻¹*a)*(x-y) by grind,iv]
    grind
  constructor <;> apply (mul_le_mul_iff_of_pos_right ha).mp <;> rw [cancel] <;> grind

theorem Survival.areaUnique (s : Survival S) (hc : CompleteUnit R)
    (ha : 0 < a) {F : R → R} (hF : Bracket (fun x => x) (fun t => S (a*t)) F)
    (ht : 0 ≤ t) : F t = a⁻¹*cdf S a t :=
  hF.unique hc (s.area ha) rfl (by intros; grind) (c:=a) (by grind)
    (fun _ _ h k => s.lip (by grind) h k) t ht

/-- Monotone-error convergence for arbitrary large real time horizons. -/
def AtInfinity (F : R → R) (m : R) :=
  ∀ ε : R, 0 < ε → ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → 0 ≤ m-F t ∧ m-F t < ε

theorem Survival.tail (s : Survival S) (ha : 0 < a) (hb : 0 ≤ b) :
    AtInfinity (fun t => b*cdf S a t) b := by
  intro ε he
  have p := mul_pos he ha
  let T := b*(ε*a)⁻¹
  have t0 : 0 ≤ T := mul_nonneg hb (by have := inv_pos_iff.mpr p; grind)
  refine ⟨T,t0,?_⟩
  intro x hx
  have q : b ≤ x*(ε*a) := by
    have e := mul_le_mul_of_nonneg_right hx (show 0 ≤ ε*a by grind)
    have i := Field.inv_mul_cancel (show ε*a ≠ 0 by grind)
    unfold T at e
    rw [Semiring.mul_assoc,i,Semiring.mul_one] at e
    exact e
  have u : 0 ≤ a := by grind
  have ht := mul_nonneg u (show 0 ≤ x by grind)
  obtain ⟨v,_,_,w⟩ := s.bounds _ ht
  have lo := mul_nonneg hb v
  have hi := mul_le_mul_of_nonneg_left w (show 0 ≤ ε by grind)
  have c := mul_le_mul_of_nonneg_right q v
  dsimp only [cdf]
  constructor
  · grind
  · by_cases h : 0 < S (a*x)
    · have := mul_pos he h; grind
    · rw [show S (a*x) = 0 by grind]; grind

#print axioms Survival.winnerUnique
#print axioms Survival.areaUnique
#print axioms Survival.tail
end EventPaid
