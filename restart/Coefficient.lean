import Elimination
import TransientSolve
import CriticalForm

/- The determinant always uses the original signed list. Peeling one
   diagonal rate off the Cramer numerator replaces one column by a unit
   vector, which preserves the positive supersolution property. -/
open Std Lean.Grind Lean.Grind.OrderedRing Upper Degree FirstStep Permutations
open Transient Critical
namespace Coeff
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {xs ys : List Nat} {A : Matrix R} {i j : Nat}

def unitCol (A : Matrix R) (j : Nat) : Matrix R :=
  fun u k => if k = j then (if u=j then 1 else 0) else A u k

theorem unitWorks (nd : xs.Nodup) (w : Works xs A) (hj : j ∈ xs) :
    Works xs (unitCol A j) := by
  obtain ⟨off,x,hx⟩ := w
  have diag : 0 < x j*A j j := by
    apply Classical.byContradiction
    intro bad
    have h : act xs A x j ≤ 0 := by
      apply nonpos
      intro k hk
      by_cases ne : j=k
      · subst k; grind
      exact mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ x k by have := (hx k hk).1; grind) (off j hj k hk ne)
    have := (hx j hj).2
    grind
  let y := fun k => if k=j then x j*A j j else x k
  constructor
  · intro u hu k hk ne
    by_cases b : k=j
    · subst k; simp only [unitCol,if_true,if_neg ne]; grind
    simp only [unitCol,if_neg b]
    exact off u hu k hk ne
  refine ⟨y,?_⟩
  intro u hu
  obtain ⟨pos,old⟩ := hx u hu
  constructor
  · unfold y; split <;> grind
  let f := fun k => y k*unitCol A j u k - x k*A u k
  have same : total xs f = f j := by
    apply single xs nd j hj
    intro k _ ne
    simp only [f,y,unitCol,if_neg ne]
    grind
  have non : 0 ≤ f j := by
    by_cases n : u=j
    · subst u; simp only [f,y,unitCol,if_true]; grind
    have := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ x j by have := (hx j hj).1; grind) (off u hu j hj n)
    simp only [f,y,unitCol,if_true,if_neg n]
    grind
  have eq : act xs (unitCol A j) y u = act xs A x u + total xs f := by
    unfold act
    rw [← plus]
    apply congrTotal
    intro k _
    unfold f; grind
  rw [eq,same]
  grind

def col (xs : List Nat) (i : Nat) (A : Matrix R) :=
  column (fixed A) xs (terms R xs) i 0 0

theorem colPos (nd : xs.Nodup) (hi : i ∈ xs) (w : Works xs A) : 0 < col xs i A := by
  obtain ⟨x,hx⟩ := solve nd w (fun _ => 1)
  have xp := positive nd w (x:=x) (fun u hu => by rw [hx u hu]; exact zero_lt_one)
  have c := cramer (fixed A) xs nd (terms R xs) (signed R xs nd) (validTerms R xs nd)
    i hi 0 0 1 x (by
      intro u hu
      rw [← hx u hu]
      unfold act
      apply congrTotal
      intro k _
      simp only [L,fixed]; grind)
  have z := mul_pos (xp i hi) (valuePos nd w)
  change 1*col xs i A = x i * value xs A at c
  grind

def pert (A : Matrix R) (ys : List Nat) (r : R) : Matrix R :=
  fun u k => if k ∈ ys then A u k + r * (if u=k then 1 else 0) else A u k

def factors (A : Matrix R) (m : Term R) (i : Nat) :=
  replace (entries (fixed A) m.1) i (fun _ _ => 1)

theorem peel (nd : xs.Nodup) (hi : i ≠ j) (hj : j ∈ xs) (no : j ∉ ys)
    (A : Matrix R) (r : R) :
    col xs i (pert A (j::ys) r) =
    col xs i (pert A ys r) + r * col xs i (pert (unitCol A j) ys r) := by
  unfold col column
  rw [blendTotal,blendTotal,blendTotal,← FirstStep.scale,← plus]
  apply congrTotal
  intro m _
  let f := factors (pert A (j::ys) r) m i
  let g := factors (pert A ys r) m i
  let h := factors (pert (unitCol A j) ys r) m i
  have ev : f j 0 0 = g j 0 0 + r*h j 0 0 := by
    simp only [f,g,h,factors,replace,if_neg (Ne.symm hi),entries,fixed,pert,
      List.mem_cons,true_or,if_true,if_neg no,unitCol]
    grind
  have eq : replace f j (fun _ _ => 1) = replace g j (fun _ _ => 1) := by
    funext k t v
    by_cases ne : k=j
    · simp [replace,ne]
    by_cases v : k=i <;> simp [f,g,factors,replace,entries,fixed,pert,ne,v]
  have eq' : replace h j (fun _ _ => 1) = replace g j (fun _ _ => 1) := by
    funext k t v
    by_cases ne : k=j
    · simp [replace,ne]
    by_cases v : k=i <;> simp [h,g,factors,replace,entries,fixed,pert,unitCol,ne,v]
  change m.2 * prod f xs 0 0 = m.2 * prod g xs 0 0 + r*(m.2 * prod h xs 0 0)
  rw [extract f j xs nd hj,extract g j xs nd hj,extract h j xs nd hj,eq,eq',ev]
  grind


theorem growSum {n : Nat} {f g : R → R} (hf : Form true n f)
    (hg : Form true (n+1) g) : Form true (n+1) (fun x => f x+g x) := by
  induction hf generalizing g with
  | zero =>
    have eq : (fun x => 0 + g x) = g := by funext x; grind
    rw [eq]; exact hg
  | @step n f a ha _ ih =>
    cases hg with
    | @step _ g b hb tail =>
      have eq : (fun x => a+x*f x+(b+x*g x)) =
          (fun x => (a+b)+x*(f x+g x)) := by funext x; grind
      rw [eq]
      exact Form.step (by have := ha rfl; have := hb rfl; grind) (ih tail)

theorem merge {n : Nat} {f g : R → R} (hf : Form true (n+1) f)
    (hg : Form true (n+1) g) : Form true (n+2) (fun x => f x+x*g x) := by
  cases hf with
  | @step _ f a ha tail =>
    have eq : (fun x => a+x*f x+x*g x) = (fun x => a+x*(f x+g x)) := by funext x; grind
    rw [eq]
    exact Form.step ha (growSum tail hg)

theorem perturbForm (nd : xs.Nodup) (hi : i ∈ xs) (w : Works xs A)
    (ny : ys.Nodup) (no : i ∉ ys) (sub : ∀ j ∈ ys, j ∈ xs) :
    Form true (ys.length+1) (fun r => col xs i (pert A ys r)) := by
  induction ys generalizing A with
  | nil =>
    have eq : (fun r => col xs i (pert A [] r)) = (fun r => col xs i A + r*0) := by
      funext r
      rw [show pert A [] r = A by funext u k; simp [pert]]
      grind
    rw [eq]
    exact Form.step (fun _ => colPos nd hi w) Form.zero
  | cons j ys ih =>
    obtain ⟨out,ndy⟩ := List.nodup_cons.mp ny
    have ne : i ≠ j := by intro e; subst i; simp at no
    have no' : i ∉ ys := by simp at no; exact no.2
    have hj := sub j (by simp)
    have sub' : ∀ l ∈ ys, l ∈ xs := fun l m => sub l (List.mem_cons.mpr (.inr m))
    have h := ih w ndy no' sub'
    have g := ih (unitWorks nd w hj) ndy no' sub'
    simp only [peel nd ne hj out,List.length_cons]
    exact merge h g

theorem columnForm (H : Mat R) {xs : List Nat} (nd : xs.Nodup) (i : Nat)
    (hi : i ∈ xs) (t : R) (w : Works xs (fun u j => H u j t)) :
    Critical.Form true xs.length (fun r => column H xs (terms R xs) i t r) := by
  have h := perturbForm nd hi w (nd.erase i) nd.not_mem_erase
    (fun _ x => List.mem_of_mem_erase x)
  have len : (xs.erase i).length+1=xs.length := by
    rw [List.length_erase_of_mem hi]
    have := List.length_pos_of_mem hi
    omega
  rw [len] at h
  have eq : (fun r => column H xs (terms R xs) i t r) =
      (fun r => col xs i (pert (fun u j => H u j t) (xs.erase i) r)) := by
    funext r
    unfold col column
    rw [blendTotal,blendTotal]
    apply congrTotal
    intro m hm
    dsimp only
    congr 1
    unfold subpiece
    apply prodAgree
    intro k hk
    by_cases ne : k=i
    · simp [replace,ne]
    have mem := nd.mem_erase_iff.mpr (And.intro ne hk)
    simp only [replace,if_neg ne,entries,fixed,pert,if_pos mem]
    grind
  rw [eq]
  exact h

#print axioms columnForm
end Coeff
