import SwitchJet
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b x y c e : R} {n k d : Nat}
open Degree FirstStep Permutations Transient
variable {H : Mat R} {xs ys : List Nat} {p : Nat → R → R} {t r : R} {i : Nat}

def update (A : Matrix R) (h w : Nat → R) (ys : List Nat) : Matrix R :=
  fun i j => if j ∈ ys then A i j + w j*h i else A i j

def put (A : Matrix R) (h : Nat → R) (j : Nat) : Matrix R :=
  fun i k => if k=j then h i else A i k

theorem unitStep (nd : xs.Nodup) (A B : Matrix R) (h : Nat → R) (i : Nat)
    (hi : i ∈ xs) (c : R)
    (change : ∀ k, B k i = A k i + c*h k)
    (same : ∀ k l, l ≠ i → B k l = A k l) :
    value xs B = value xs A + c*value xs (put A h i) := by
  unfold value det
  rw [blendTotal,blendTotal,blendTotal,←FirstStep.scale,←FirstStep.plus]
  apply congrTotal
  intro m _
  have e : replace (entries (fixed B) m.1) i (fun _ _ => 1) =
      replace (entries (fixed A) m.1) i (fun _ _ => 1) := by
    funext j t r
    by_cases a : j=i
    · simp [replace,a]
    simp [replace,a,entries,fixed,same _ _ a]
  have f : replace (entries (fixed (put A h i)) m.1) i (fun _ _ => 1) =
      replace (entries (fixed A) m.1) i (fun _ _ => 1) := by
    funext j t r
    by_cases a : j=i <;> simp [replace,a,entries,fixed,put]
  unfold piece
  rw [extract _ i _ nd hi,extract (entries (fixed A) m.1) i _ nd hi,
    extract (entries (fixed (put A h i)) m.1) i _ nd hi,e,f]
  simp only [entries,fixed,put,if_true,change]
  grind

theorem stableColumn (nd : xs.Nodup) (hi : i ∈ xs) (A : Matrix R) (h w : Nat → R)
    (ny : ys.Nodup) (no : i ∉ ys) (sub : ∀ j ∈ ys, j ∈ xs) :
    value xs (put (update A h w ys) h i) = value xs (put A h i) := by
  induction ys with
  | nil =>
    rw [show update A h w []=A by funext x y; simp [update]]
  | cons j ys ih =>
    obtain ⟨nj,ny⟩ := List.nodup_cons.mp ny
    obtain ⟨ne,no⟩ := show i≠j ∧ i ∉ ys by simpa using no
    rw [←ih ny no (fun k a => sub _ (by simp [a]))]
    apply addColumn nd _ _ j i (sub _ (by simp)) hi (Ne.symm ne) (w j)
    · intro k
      simp [put,update,Ne.symm ne,nj]
    · intro k l u
      simp [put,update,u]

theorem rankOne (nd : xs.Nodup) (A : Matrix R) (h w : Nat → R)
    (ny : ys.Nodup) (sub : ∀ j ∈ ys, j ∈ xs) :
    value xs (update A h w ys) =
      value xs A + total ys (fun j => w j*value xs (put A h j)) := by
  induction ys with
  | nil =>
    rw [show update A h w []=A by funext x y; simp [update],total]; grind
  | cons j ys ih =>
    obtain ⟨nj,ny⟩ := List.nodup_cons.mp ny
    have ss : ∀ k ∈ ys, k ∈ xs := fun _ a => sub _ (by simp [a])
    have hj := sub j (by simp)
    have e := unitStep nd (update A h w ys) (update A h w (j::ys)) h j hj (w j)
      (by intro k; simp [update,nj]) (by intro k l u; simp [update,u])
    rw [e,stableColumn nd hj A h w ny nj ss,ih ny ss,total]; grind

theorem putValue (nd : xs.Nodup) (hi : i ∈ xs) (H : Mat R) (t r : R) (h : Nat → R) :
    value xs (put (fun u j => L H u j t r) h i) =
      total (terms R xs) (fun m => m.2 * subpiece H m xs i t r * h (m.1 i)) := by
  unfold value det
  rw [blendTotal]
  apply congrTotal
  intro m _
  let A := fixed (put (fun u j => L H u j t r) h i)
  have e : prod (replace (entries A m.1) i (fun _ _ => 1)) xs 0 0 =
      subpiece H m xs i t r := by
    apply prodAgree
    intro j _
    by_cases ne : j=i <;> simp [replace,ne,entries,A,fixed,put,L] <;> grind
  change m.2 * piece A m xs 0 0 = _
  unfold piece
  rw [extract _ i _ nd hi,e]
  simp only [entries,A,fixed,put,if_true]; grind

#print axioms rankOne
end Switch
