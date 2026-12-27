import SwitchLine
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


theorem Positive.norm (v : Positive as p) :
    normalized (fun i (_ : R) => p i) (ks as.length) := by
  intro t; rw [blendTotal,←v.2]; apply congrTotal; intros; rw [v.2]; grind

def numerator (as : List R) (p : Nat → R) (t r : R) :=
  1+r*combine as p (Q t r)
def denominator (as : List R) (p : Nat → R) (t r : R) :=
  Q t r as-combine as p (Q t r)

noncomputable def mean (as : List R) (p : Nat → R) (t r : R) :=
  FiniteChain.mean (Transient.fixed (mat as t)) (ks as.length) (fun i _ => p i) 0 r

theorem numPos (v : Pos as) (p0 : Positive as p) (t : R) (l : 0≤r) :
    0<numerator as p t r := by
  have e : 0≤combine as p (Q t r) := by
    unfold combine
    apply Transient.nonneg
    intro i h
    have q : Pos (as.drop (i+1)) := fun x m => v _ (List.mem_of_mem_drop m)
    exact mul_nonneg (le_of_lt (p0.1 _ (mem.mp h))) (jumps t l q).1
  have := mul_nonneg l e; unfold numerator; grind

def diff (as : List R) (t r : R) (i : Nat) := Q t r as-Q t r (as.drop (i+1))

theorem nextQ (v : Pos as) (m : i<as.length) :
    line as t i (diff as t r)+r*diff as t r i = P t r as := by
  have b : before i (diff as t r)=Q t r as-Q t r (as.drop i) := by
    cases i with
    | zero => simp only [before,if_true,List.drop_zero]; grind
    | succ i => simp [before,diff]
  have c : after as.length i (diff as t r)=Q t r as-Q t r (as.drop (i+2)) := by
    unfold after diff
    split
    · rfl
    rename_i h
    rw [List.drop_eq_nil_of_le (show as.length≤i+1 by omega),
      List.drop_eq_nil_of_le (show as.length≤i+2 by omega)]
  obtain ⟨a,bs,e⟩ := splitAt m
  have u : as.drop (i+1)=bs := by rw [←List.drop_drop,e]; rfl
  have w : as.drop (i+2)=bs.tail := by rw [←List.drop_drop,e]; cases bs <;> rfl
  have h := speedPos v m
  unfold speed at h
  rw [e,List.headD_cons] at h
  rw [line,b,c]
  unfold speed diff P
  rw [e,List.headD_cons,u,w,Q.eq_2 (a:=a)]
  have f := invId h
  have := congrArg (·*(r*Q t r bs)) f
  grind

theorem diffAvg (v : Positive as p) (t r : R) :
    total (ks as.length) (fun i => p i*diff as t r i)=denominator as p t r := by
  have h : total (ks as.length) (fun i => p i*diff as t r i) + combine as p (Q t r) =
      Q t r as * total (ks as.length) p := by
    unfold combine; rw [←plus,←FirstStep.scale]; apply congrTotal; intro i _
    unfold diff; grind
  rw [v.2] at h; unfold denominator; grind

theorem momentEq (b : Biased as t) (v : Positive as p) (l : 0≤r) :
    mean as p t r*numerator as p t r = denominator as p t r := by
  have pos := numPos b.v v t l
  have ok := b.physical v
  let c := (numerator as p t r)⁻¹
  have e : c*numerator as p t r=1 := invId pos
  have h : c*denominator as p t r=mean as p t r := by
    apply ((ok.uniqueMean (distinct _) v.norm l).2 _).mp
    refine ⟨fun i => c*diff as t r i,?_,?_⟩
    · rw [←diffAvg v,←FirstStep.scale]; apply congrTotal; intros; grind
    intro i m
    have w : total (ks as.length) (fun j => (c*diff as t r j) *
           L (Transient.fixed (mat as t)) i j 0 r)=
        c*act (ks as.length) (Transient.shift (mat as t) r) (diff as t r) i := by
      unfold act; rw [←FirstStep.scale]; apply congrTotal; intros
      unfold L Transient.fixed Transient.shift; grind
    rw [w,actShift (distinct _) _ _ _ _ m,lineAct as t (mem.mp m),
       nextQ b.v (mem.mp m)]
    unfold P denominator
    unfold numerator at e
    grind
  rw [←h]
  have := congrArg (·*denominator as p t r) e
  grind

#print axioms momentEq
end Path
end Switch.Design
