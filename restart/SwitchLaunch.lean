import SwitchStages
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.Design
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b x y c e : R} {n k d : Nat}
open FirstStep
variable {X Y : Nat → R} {is : List Nat} {i : Nat} {r s h m : R}
variable {B D τ H : R} {S T : R → Prop} {z : Bool}
variable {j : Site R} {xs ys us : List (Site R)}
variable {V : (Nat → R) → R → R → R} {A E : R → R}

open Transient Degree
variable {u : R}

namespace Path
variable {t K L δ : R} {as bs : List R}

variable {F G J U W : FieldFn R}

variable {κ : R} {p q : Nat → R}


def Positive (as : List R) (p : Nat → R) :=
  (∀ i, i<as.length → 0<p i) ∧ total (ks as.length) p=1

theorem fullStep (κ a : R) (as : List R) :
    full κ (a::as) = a::full κ as := rfl

theorem baseStep (_k : 0<κ) (a : R) (as : List R) (r : R) :
    Q 0 r (full κ (a::as)) = Q 0 r (full κ as)+a⁻¹*(1+κ⁻¹*r)*prod as r := by
  have e := fullId κ as r
  unfold P at e
  have := congrArg (·*a⁻¹) e
  rw [fullStep,Q]; grind

theorem baseline (k : 0<κ) (v : Faster κ as) :
    ∃ p, Positive (full κ as) p ∧ ∀ r,
      Q 0 r (full κ as) = combine (full κ as) p (Q 0 r)+κ⁻¹*prod as r := by
  induction as with
  | nil =>
    refine ⟨fun _ => 1,⟨by intros; grind,?_⟩,?_⟩
    · change total (ks 1) _=1
      rw [tot]; simp [ks,total]; grind
    intro r
    change Q 0 r [κ] = combine [κ] _ _ + _
    rw [combineStep,prod,Q.eq_2,List.tail_nil,Q.eq_1]
    simp only [combine,List.length_nil,ks,total]; grind
  | cons a as ih =>
    have l := v a (by simp)
    have ap := lt_trans k l
    obtain ⟨p,⟨m,n⟩,b⟩ := ih (fun x h => v x (by simp [h]))
    have y := inv_pos_iff.mpr ap
    have z := invId ap
    have yi := invId k
    have := mul_lt_mul_of_pos_right l y
    have := mul_pos k y
    refine ⟨push (κ*a⁻¹) (fun i => (1-κ*a⁻¹)*p i),⟨?_,?_⟩,?_⟩
    · intro i h
      rw [fullStep,List.length_cons] at h
      cases i with
      | zero => rw [push]; grind
      | succ i => exact mul_pos (by grind) (m _ (by omega))
    · rw [fullStep,List.length_cons,tot]
      simp only [push,FirstStep.scale,n]; grind
    intro r
    rw [baseStep k,fullStep,combineStep,prod]
    simp only [push,combineScale]
    have := b r
    have := congrArg (·*(a⁻¹*prod as r)) yi
    grind

theorem baseNumerator (_k : 0<κ) (e :
    Q 0 r (full κ as)=combine (full κ as) p (Q 0 r)+κ⁻¹*prod as r) :
    1+r*combine (full κ as) p (Q 0 r)=prod as r := by
  have := fullId κ as r
  unfold P at this
  rw [e] at this; grind

theorem liftQ (v : Pos (a::as)) (p : Nat → R) :
    ∃ q, total (ks (a::as).length) q=0 ∧ ∀ r,
      combine (a::as) q (Q 0 r) = total (ks as.length) p+r*combine as p (Q 0 r) := by
  induction as generalizing a p with
  | nil =>
    refine ⟨fun _ => 0,vanish _ _ (by simp),?_⟩
    intro r
    rw [combineStep]
    simp only [combine,List.length_nil,ks,total,Q]; grind
  | cons b bs ih =>
    obtain ⟨q,z,e⟩ := ih (a:=b) (fun x m => v x (by simp [m])) (fun i => p (i+1))
    let f := push (-(b*p 0)) (fun _ => 0)
    refine ⟨push (b*p 0) (fun i => f i+q i),?_,?_⟩
    · rw [List.length_cons,tot]; simp only [push]
      rw [plus,z]
      unfold f
      rw [List.length_cons,tot]; simp only [push]; rw [vanish _ _ (by simp)]; grind
    intro r
    rw [combineStep]; simp only [push]
    rw [combineAdd,e,combineStep (p:=f),List.length_cons,tot,combineStep (p:=p)]
    have h : combine bs (fun i => f (i+1)) (Q 0 r)=0 := by
      apply vanish; intros; simp only [f,push]; grind
    rw [h,show f 0= -(b*p 0) from rfl,Q.eq_2 (a:=b)]
    have eq := invId (v b (by simp))
    have := congrArg (·*(p 0)) eq
    have := congrArg (·*(p 0*r*Q 0 r bs)) eq
    grind

#print axioms liftQ
#print axioms baseline
end Path
end Switch.Design
