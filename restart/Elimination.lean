import Permutations
import Transient
open Std Lean.Grind Lean.Grind.OrderedRing Upper Degree FirstStep Permutations
open Lean.Grind.Field.IsOrdered
namespace Transient
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def fixed (A : Matrix R) : Mat R := fun i j _ => A i j
def value (xs : List Nat) (A : Matrix R) :=
  det (fixed A) xs (terms R xs) 0 0

theorem prodAgree (v w : Nat → Fn R) (xs : List Nat) (t r u z : R)
    (h : ∀ i ∈ xs, v i t r = w i u z) : prod v xs t r = prod w xs u z := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    simp only [prod,h j (by simp),ih (fun i hi => h i (List.mem_cons.mpr (.inr hi)))]

theorem valueAt (H : Mat R) (xs : List Nat) (t r : R) :
    det H xs (terms R xs) t r = value xs (fun i j => L H i j t r) := by
  unfold value det
  rw [blendTotal,blendTotal]
  apply congrTotal
  intro m _
  unfold piece
  rw [prodAgree _ (entries (fixed (fun i j => L H i j t r)) m.1) xs t r 0 0]
  intro i _
  simp only [entries,fixed,L]
  grind

theorem addColumn {xs : List Nat} (nd : xs.Nodup) (A B : Matrix R) (i j : Nat)
    (hi : i ∈ xs) (hj : j ∈ xs) (ne : i ≠ j) (c : R)
    (change : ∀ k, B k i = A k i + c*A k j)
    (same : ∀ k l, l ≠ i → B k l = A k l) :
    value xs B = value xs A := by
  have eq (m : Term R) : m.2 * piece (fixed B) m xs 0 0 =
      m.2 * piece (fixed A) m xs 0 0 + c * K (fixed A) xs m i j 0 0 := by
    have aux : replace (entries (fixed B) m.1) i (fun _ _ => 1) =
        replace (entries (fixed A) m.1) i (fun _ _ => 1) := by
      funext l t r
      by_cases x : l=i
      · simp [replace,x]
      simp [replace,x,entries,fixed,same _ _ x]
    unfold piece K subpiece
    rw [extract _ i _ nd hi, extract (entries (fixed A) m.1) i _ nd hi,aux]
    simp only [entries,L,fixed,change]
    grind
  unfold value det
  rw [blendTotal,blendTotal,congrTotal _ _ _ (fun m _ => eq m),plus,scale,
      duplicate _ xs nd _ (signed R xs nd) i j hi hj ne]
  grind

def sweep (A : Matrix R) (a : Nat) (ys : List Nat) : Matrix R :=
  fun i j => if j ∈ ys then schur A a i j else A i j

theorem sweepColumns (a : Nat) (xs : List Nat) (nd : (a::xs).Nodup) (A : Matrix R)
    (ys : List Nat) (sub : ∀ i ∈ ys, i ∈ xs) (ny : ys.Nodup) :
    value (a::xs) (sweep A a ys) = value (a::xs) A := by
  induction ys with
  | nil =>
    have eq : sweep A a [] = A := by funext i j; simp [sweep]
    rw [eq]
  | cons i ys ih =>
    obtain ⟨no,ny⟩ := List.nodup_cons.mp ny
    have na := (List.nodup_cons.mp nd).1
    have hi := sub i (by simp)
    have ne : i ≠ a := by intro e; subst i; contradiction
    have n : a ∉ ys := fun h => na (sub _ (by simp [h]))
    rw [←ih (fun j h => sub _ (List.mem_cons.mpr (.inr h))) ny]
    apply addColumn nd _ _ i a (by simp [hi]) (by simp) ne (-((A a a)⁻¹*A a i))
    · intro k
      simp only [sweep,List.mem_cons,true_or,if_true,if_neg no,if_neg n,schur]
      grind
    · intro k l h
      simp [sweep,h]

theorem expand (a : Nat) (xs : List Nat) (nd : (a::xs).Nodup) (A : Matrix R)
    (ha : A a a ≠ 0) :
    value (a::xs) A = A a a * value xs (schur A a) := by
  rw [←sweepColumns a xs nd A xs (fun _ h => h) (List.nodup_cons.mp nd).2]
  obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
  let B := sweep A a xs
  let f := fun m : Term R => m.2*piece (fixed B) m (a::xs) 0 0
  have same : ∀ m ∈ terms R xs, f m = A a a*(m.2*piece (fixed (schur A a)) m xs 0 0) := by
    intro m hm
    have fix := outside R xs nd m hm a no
    have e : entries (fixed B) m.1 a 0 0 = A a a := by
      simp only [entries,fixed,B,sweep,fix,if_neg no]
      grind
    have q : piece (fixed B) m xs 0 0 = piece (fixed (schur A a)) m xs 0 0 := by
      apply prodAgree
      intro i hi
      simp only [entries,fixed,B,sweep,if_pos hi]
    change m.2 * (entries (fixed B) m.1 a 0 0 * piece (fixed B) m xs 0 0) = _
    rw [q,e]; grind
  have van : ∀ m ∈ blocks a (terms R xs) xs, f m = 0 := by
    intro m hm
    obtain ⟨j,mj,r⟩ := List.mem_flatMap.mp hm
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp r
    have ne : j ≠ a := by intro k; subst j; contradiction
    have fix := outside R xs nd u mu a no
    have e : entries (fixed B) (FirstStep.flip a j u).1 j 0 0 = 0 := by
      simp only [entries,FirstStep.flip,if_neg ne,if_true,fix,fixed,B,sweep,if_pos mj,schur]
      have := Field.mul_inv_cancel ha
      grind
    unfold f piece
    simp only [prod]
    rw [extract _ j xs nd mj, e]
    grind
  unfold value det
  rw [blendTotal,blendTotal]
  change total (terms R xs ++ blocks a (terms R xs) xs) f = _
  rw [totalAppend,vanish _ _ van,congrTotal _ f _ same,scale]
  grind

theorem valuePos {xs : List Nat} {A : Matrix R} (nd : xs.Nodup)
    (h : Works xs A) : 0 < value xs A := by
  induction xs generalizing A with
  | nil =>
    simp only [value,det,terms,blend,piece,prod]
    have := zero_lt_one (R:=R)
    grind
  | cons i xs ih =>
    have p := pivot nd h
    rw [expand i xs nd A (by grind)]
    exact mul_pos p (ih (List.nodup_cons.mp nd).2 (reduce nd h))

#print axioms valuePos
end Transient
