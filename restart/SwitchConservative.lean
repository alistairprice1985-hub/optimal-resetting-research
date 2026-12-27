import SwitchRank
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b x y c e : R} {n k d : Nat}
open Degree FirstStep Permutations Transient
variable {H : Mat R} {xs ys : List Nat} {p : Nat → R → R} {t r : R} {i : Nat}

def shift (H : Mat R) (xs : List Nat) (t : R) (u : Nat) :=
  -act xs (fun i j => H i j t) (fun _ => 1) u

def restore (H : Mat R) (xs : List Nat) (p : Nat → R → R) (t : R) :=
  update (fun i j => H i j t) (shift H xs t) (fun j => p j t) xs

theorem rowSum (nd : xs.Nodup) (hi : i ∈ xs) (H : Mat R) (t r : R) :
    total xs (fun j => L H i j t r) + shift H xs t i = r := by
  have e : total xs (fun j => r*(if i=j then 1 else 0))=r := by
    rw [single _ nd i hi _ (by intro j _ ne; simp [Ne.symm ne]; grind)]
    simp; grind
  have u : act xs (fun i j => H i j t) (fun _ => 1) i = total xs (fun j => H i j t) := by
    apply congrTotal; intros; grind
  unfold L shift
  rw [plus,e,u]; grind

theorem putShift (nd : xs.Nodup) (hi : i ∈ xs) (H : Mat R) (t r : R) :
    value xs (put (fun u j => L H u j t r) (shift H xs t) i) =
     r*column H xs (terms R xs) i t r - det H xs (terms R xs) t r := by
  rw [putValue nd hi]
  let f := fun m j => FirstStep.K H xs m i j t r
  have b : total (terms R xs) (fun m => total xs (f m)) = det H xs (terms R xs) t r := by
    rw [exchange,single _ nd i hi _ (by
      intro j hj ne
      exact duplicate H xs nd _ (signed R xs nd) i j hi hj (Ne.symm ne) t r)]
    exact diagonal H xs nd _ i hi t r
  have a : total (terms R xs) (fun m => m.2*subpiece H m xs i t r*shift H xs t (m.1 i)) +
      total (terms R xs) (fun m => total xs (f m)) = r*column H xs (terms R xs) i t r := by
    unfold column
    rw [←plus,blendTotal,←FirstStep.scale]
    apply congrTotal
    intro m hm
    have j := rowSum nd ((validTerms R xs nd m hm).1 i hi) H t r
    have z := congrArg (m.2*subpiece H m xs i t r*·) j
    unfold f FirstStep.K
    rw [FirstStep.scale]
    grind
  rw [b] at a; grind

theorem totalLaw (norm : normalized p xs) (t : R) : total xs (fun j => p j t) = 1 := by
  have e := norm t
  rw [blendTotal] at e
  rw [←e]
  apply congrTotal; intros; grind

theorem determinant (nd : xs.Nodup) (H : Mat R) (norm : normalized p xs) (t r : R) :
    det (fixed (restore H xs p t)) xs (terms R xs) 0 r =
    r*B H xs (terms R xs) p t r := by
  have e : (fun i j => L (fixed (restore H xs p t)) i j 0 r) =
      update (fun i j => L H i j t r) (shift H xs t) (fun j => p j t) xs := by
    funext i j
    by_cases a : j ∈ xs <;> simp only [restore,update,L,fixed,if_pos,a] <;> grind
  rw [valueAt,e,rankOne nd _ _ _ nd (fun _ h => h),←valueAt]
  unfold B
  rw [blendTotal]
  let d := det H xs (terms R xs) t r
  have h : total xs (fun i => p i t *
      value xs (put (fun u j => L H u j t r) (shift H xs t) i)) =
      total xs (fun i => r*(p i t*column H xs (terms R xs) i t r)+(-d)*p i t) := by
    apply congrTotal
    intro i hi
    rw [putShift nd hi]
    unfold d; grind
  rw [h,plus,FirstStep.scale,FirstStep.scale,totalLaw norm]
  unfold d; grind

theorem conservative (norm : normalized p xs) (ok : FiniteChain.Physical H xs p t) :
    Off xs (restore H xs p t) ∧
    ∀ i ∈ xs, act xs (restore H xs p t) (fun _ => 1) i = 0 := by
  constructor
  · intro i hi j hj ne
    have a := ok.escape.1 i hi j hj ne
    have b : shift H xs t i ≤ 0 := by unfold shift; have := ok.row i hi; grind
    have := mul_nonpos_of_nonneg_of_nonpos (ok.mass j hj) b
    simp only [restore,update,if_pos hj]; grind
  intro i hi
  have w : act xs (restore H xs p t) (fun _ => 1) i =
      total xs (fun j => 1*H i j t+shift H xs t i*p j t) := by
    apply congrTotal
    intro j hj
    simp only [restore,update,if_pos hj]; grind
  rw [w,plus,FirstStep.scale xs (shift H xs t i),totalLaw norm]
  unfold shift act; grind

#print axioms determinant
#print axioms conservative
end Switch
