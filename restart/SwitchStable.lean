import SwitchPerturb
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

namespace Path
variable {t K L δ : R} {as bs : List R}

variable {F G J U W : FieldFn R}


theorem robustReady (p : Plan H τ T (steep ys) xs)
    (v : ValidList ys) (u : (ids (ys++xs)).Nodup)
    (a : mass (ys++xs)≤1) (h : 0≤H) (s : FitsAt V (ys++xs) τ H t G)
    (q : ∀ i∈xs, Local G t i) :
    Ready V T xs := by
  induction xs generalizing ys T with
  | nil => exact .nil T
  | cons j xs ih =>
    cases p with
    | next hd tail =>
      have nd := u
      unfold ids at nd
      rw [List.map_append,List.map_cons] at nd
      have nt := List.pairwise_append.mp nd
      have ht : Slice j ys xs H τ T := by
        refine ⟨hd,v,tail.info.1,?_,(List.nodup_cons.mp nt.2.1).1,?_,h⟩
        · intro m; exact nt.2.2 _ m _ (by simp) rfl
        change mass (assembly ys j xs) ≤ 1 at a
        rw [splitMass] at a
        have := v.massNN; have := tail.info.1.massNN; grind
      apply Ready.next hd (s.bounds ht (q j (by simp)))
      have e : steep (ys++[j])=steep ys+j.steep := by
        unfold steep; rw [Permutations.totalAppend]; simp [total]; grind
      refine ih (ys:=ys++[j]) (by rw [e]; exact tail) ?_ ?_ ?_ ?_ ?_
      · intro i m
        rcases List.mem_append.mp m with l|l
        · exact v _ l
        have : i=j := by simpa using l
        subst i; exact hd.toValid
      · simpa using u
      · simpa using a
      · simpa using s
      exact fun i l => q i (by simp [l])

theorem localGrid (p : Plan H τ T a xs) (g : Reg G) :
    Eventually (fun t => ∀ i∈xs, Local G t i) := by
  apply Eventually.forallList xs
  induction p with
  | nil => simp
  | next hd _ ih =>
    intro i l
    rcases List.mem_cons.mp l with rfl|l
    · exact localAt g hd.toValid hd.dp
    exact ih i l

theorem onTop (v : ValidList xs) (g : Reg G) (tp : 0<τ) (bp : 0<B) :
    Eventually (fun t => ∀ X, Cube X → ∀ c, 0<c → c≤B →
      0<peak xs τ (extra true B τ) X τ - c*τ+t*G t X τ) := by
  have a := mul_pos bp tp
  obtain ⟨δ,d,e⟩ := Fixed.tiny 2 a
  apply (g.tiny d).map
  intro t _ h X u c _ l
  have w : ValidList xs → 0≤wave xs X τ := fun v => (waveBound v u (le_of_lt tp)).1
  have eq : lost τ (extra true B τ) τ=2*B*τ := by
    have r : 0<τ+τ := by grind
    apply cancelR r
    rw [show lost τ (extra true B τ) τ*(τ+τ)=extra true B τ*τ from denom r]
    simp only [extra,if_true]; grind
  have b := h.value _ u τ (le_of_lt tp)
  have := mul_le_mul_of_nonneg_right l (le_of_lt tp)
  unfold Box at b; unfold peak; rw [eq]; have := w v; grind

#print axioms robustReady
end Path
end Switch.Design
