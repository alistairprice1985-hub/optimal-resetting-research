import SwitchLaunch
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.Design
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a x y c e : R} {n k d : Nat}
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


def speed (as : List R) (i : Nat) := (as.drop i).headD 0

def before (i : Nat) (x : Nat → R) := if i=0 then 0 else x (i-1)
def after (n i : Nat) (x : Nat → R) := if i+1<n then x (i+1) else x i

def line (as : List R) (t : R) (i : Nat) (x : Nat → R) :=
  speed as i*(x i-before i x) + (speed as i*(t*t))*(x i-after as.length i x)

def mat (as : List R) (t : R) : Matrix R :=
  fun i j => line as t i (unit R j)

theorem splitAt (m : i<as.length) : ∃ a bs, as.drop i=a::bs := by
  cases e : as.drop i with
  | nil => have := congrArg List.length e; simp at this; omega
  | cons a bs => exact ⟨a,bs,rfl⟩

theorem speedPos (v : Pos as) (m : i<as.length) : 0<speed as i := by
  obtain ⟨a,bs,e⟩ := splitAt m
  unfold speed; rw [e]; apply v
  exact List.mem_of_mem_drop (i:=i) (by rw [e]; simp)

theorem lineAct (as : List R) (t : R) (m : i<as.length) (x : Nat → R) :
    act (ks as.length) (mat as t) x i=line as t i x := by
  have f (j : Nat) (l : j<as.length) : Lin (R:=R) (ks as.length) (fun x => x j) :=
    .eval (distinct _) (mem.mpr l)
  have a : Lin (R:=R) (ks as.length) (before i) := by
    by_cases b : i=0
    · simp only [b]; exact .zero
    unfold before; simp only [if_neg b]; exact f _ (by omega)
  have b : Lin (R:=R) (ks as.length) (after as.length i) := by
    by_cases b : i+1<as.length
    · unfold after; simp only [if_pos b]; exact f _ b
    unfold after; simp only [if_neg b]; exact f _ m
  have k : Lin (ks as.length) (line as t i) :=
    (((f i m).sub a).scale _).add (((f i m).sub b).scale _)
  exact k x

theorem lineSum (m : i<as.length) :
    act (ks as.length) (mat as t) (fun _ => 1) i=if i=0 then speed as i else 0 := by
  rw [lineAct as t m]
  unfold line before after; split <;> split <;> grind

theorem lineOff (m : i<as.length) (k : i≠n) :
    mat as t i n = (if n+1=i then -speed as i else 0)+
      (if i+1=n ∧ n<as.length then -(speed as i*(t*t)) else 0) := by
  unfold mat line before after unit
  simp only [if_neg k]
  repeat' first | split
  all_goals grind

structure Biased (as : List R) (t : R) : Prop where
  v : Pos as
  l : 0<t

namespace Biased
variable (b : Biased as t)
include b

theorem off : Off (ks as.length) (mat as t) := by
  intro i h j _ e
  have m := mem.mp h
  have p := speedPos b.v m
  have := mul_pos p (mul_pos b.l b.l)
  rw [lineOff m e]; split <;> split <;> grind

theorem row : Row (ks as.length) (mat as t) := by
  intro i h
  rw [lineSum (mem.mp h)]
  have := speedPos b.v (mem.mp h); split <;> grind

theorem escape : Escapes (ks as.length) (mat as t) := by
  rintro S ⟨i,m,u⟩
  induction i with
  | zero =>
    refine ⟨0,m,u,.inl ?_⟩
    rw [lineSum (mem.mp m),if_pos rfl]; exact speedPos b.v (mem.mp m)
  | succ i ih =>
    have v : i∈ks as.length := mem.mpr (Nat.lt_of_succ_lt (mem.mp m))
    by_cases h : S i
    · exact ih v h
    refine ⟨_,m,u,.inr ⟨_,v,h,?_⟩⟩
    rw [lineOff (mem.mp m) (by omega),if_pos rfl,if_neg (by omega)]
    have := speedPos b.v (mem.mp m); grind

theorem physical (p : Positive as q) :
    FiniteChain.Physical (Transient.fixed (mat as t)) (ks as.length) (fun i _ => q i) 0 :=
  FiniteChain.fromGraph (distinct _) b.off b.row b.escape (fun _ m => le_of_lt (p.1 _ (mem.mp m)))

end Biased
#print axioms Biased.escape
end Path
end Switch.Design
