import SwitchPermutation
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b x y c e : R} {n k d : Nat}
open Degree FirstStep Permutations Transient
variable {H : Mat R} {xs ys : List Nat} {p : Nat → R → R} {t r : R} {i : Nat}

variable {j : Nat}
theorem valueEq (nd : xs.Nodup) (A B : Matrix R)
    (u : ∀ i ∈ xs, ∀ j ∈ xs, A i j=B i j) : value xs A=value xs B := by
  unfold value det
  rw [blendTotal,blendTotal]
  apply congrTotal
  intro m hm
  unfold piece
  apply congrArg (m.2*·)
  apply prodAgree
  intro j hj
  simp only [entries,fixed,u _ ((validTerms R xs nd m hm).1 _ hj) j hj]

theorem headValue (nd : (i::xs).Nodup) (A : Matrix R) :
    value (i::xs) A = A i i * value xs A +
      total xs (fun j => (-A i j)*value xs (put A (fun k => A k i) j)) := by
  have alt := canonical R nd
  obtain ⟨no,ny⟩ := List.nodup_cons.mp nd
  have sub := alt.restrict no
  let F := fun m : Term R => m.2*piece (fixed A) m (i::xs) 0 0
  have e : total (keep (terms R (i::xs)) i) F = A i i * value xs A := by
    rw [sub.same ny]
    unfold value det
    rw [blendTotal,←FirstStep.scale]
    apply congrTotal
    intro m hm
    have k := outside R xs ny m hm i no
    simp only [F,piece,prod,entries,fixed,k]; grind
  have v : value (i::xs) A=total (terms R (i::xs)) F := blendTotal _ _ _ _ _
  rw [v,alt.split nd,e]
  apply congrArg (A i i * value xs A + ·)
  apply congrTotal
  intro j hj
  rw [sub.same ny]
  unfold value det
  rw [blendTotal,←FirstStep.scale]
  apply congrTotal
  intro m hm
  have k := outside R xs ny m hm i no
  have ne : j ≠ i := by grind
  have aux : piece (fixed A) (FirstStep.flip i j m) xs 0 0 =
      A i j * subpiece (fixed A) m xs j 0 0 := by
    unfold piece subpiece
    rw [extract _ j _ ny hj]
    have q : prod (replace (entries (fixed A) (FirstStep.flip i j m).1) j (fun _ _ => 1)) xs 0 0 =
        prod (replace (entries (fixed A) m.1) j (fun _ _ => 1)) xs 0 0 := by
      apply prodAgree
      intro a ha
      have d : a≠i := by grind
      by_cases r : a=j <;> simp [replace,r,entries,FirstStep.flip,d]
    rw [q]
    simp only [entries,FirstStep.flip,if_neg ne,if_true,k,fixed]; grind
  have aux2 : piece (fixed (put A (fun k => A k i) j)) m xs 0 0 =
      A (m.1 j) i * subpiece (fixed A) m xs j 0 0 := by
    unfold piece subpiece
    rw [extract _ j _ ny hj]
    have q : prod (replace (entries (fixed (put A (fun k => A k i) j)) m.1) j (fun _ _ => 1)) xs 0 0 =
        prod (replace (entries (fixed A) m.1) j (fun _ _ => 1)) xs 0 0 := by
      apply prodAgree
      intro a ha
      by_cases r : a=j <;> simp [replace,r,entries,fixed,put]
    rw [q]
    simp only [entries,fixed,put,if_true]; grind
  change (-m.2)*(entries (fixed A) (FirstStep.flip i j m).1 i 0 0 *
    piece (fixed A) (FirstStep.flip i j m) xs 0 0) = _
  rw [aux,aux2]
  simp only [entries,FirstStep.flip,if_true,fixed]; grind

theorem putScale (nd : xs.Nodup) (hi : i ∈ xs) (A : Matrix R) (w : Nat → R) (c : R) :
    value xs (put A (fun x => c*w x) i)=c*value xs (put A w i) := by
  have f (g : Nat → R) : value xs (put A g i) =
      total (terms R xs) (fun m => m.2*subpiece (fixed A) m xs i 0 0 * g (m.1 i)) := by
    have e := putValue nd hi (fixed A) 0 0 g
    rw [show (fun u j => L (fixed A) u j 0 0)=A by funext u j; unfold L fixed; grind] at e
    exact e
  rw [f,f,←FirstStep.scale]
  apply congrTotal; intros; grind

abbrev char (xs : List Nat) (A : Matrix R) (x : R) := value xs (Transient.shift A x)
abbrev co (xs : List Nat) (A : Matrix R) (w : Nat → R) (i : Nat) (x : R) :=
  value xs (put (Transient.shift A x) w i)

theorem headChar (nd : (i::xs).Nodup) (A : Matrix R) (x : R) :
    char (i::xs) A x=(x+A i i)*char xs A x-
      total xs (fun j => (-A i j)*co xs A (fun k => -A k i) j x) := by
  obtain ⟨no,ny⟩ := List.nodup_cons.mp nd
  rw [char,headValue nd]
  have e : total xs (fun j => (-(Transient.shift A x) i j)*
      value xs (put (Transient.shift A x) (fun k => (Transient.shift A x) k i) j)) =
      (-1)*total xs (fun j => (-A i j)*co xs A (fun k => -A k i) j x) := by
    rw [←FirstStep.scale]
    apply congrTotal
    intro j hj
    have v : co xs A (fun k => -A k i) j x =
        (-1)*value xs (put (Transient.shift A x) (fun k => (Transient.shift A x) k i) j) := by
      rw [←putScale ny hj]
      apply valueEq ny
      intro k hk l hl
      have d : k≠i := by grind
      by_cases u : l=j <;> simp [put,Transient.shift,d,u] <;> grind
    rw [v]
    have u : i≠j := by grind
    have q : (Transient.shift A x) i j=A i j := by simp [Transient.shift,u]; grind
    rw [q]; grind
  rw [e]
  have q : (Transient.shift A x) i i=A i i+x := by simp [Transient.shift]; grind
  rw [q]; unfold char; grind

theorem headCo (nd : (i::xs).Nodup) (A : Matrix R) (w : Nat → R) (x : R) :
    co (i::xs) A w i x=w i*char xs A x+
      total xs (fun j => (-A i j)*co xs A w j x) := by
  obtain ⟨no,ny⟩ := List.nodup_cons.mp nd
  rw [co,headValue nd]
  have e : value xs (put (Transient.shift A x) w i)=char xs A x := by
    apply valueEq ny
    intro k hk j hj
    simp [put,show j≠i by grind]
  rw [e]
  simp only [put,if_true]
  apply congrArg (w i * char xs A x + ·)
  apply congrTotal
  intro j hj
  have ne : i ≠ j := by grind
  have v : - (if j=i then w i else Transient.shift A x i j) = - A i j := by
    simp [Ne.symm ne,Transient.shift,ne]; grind
  rw [v]
  apply congrArg ((-A i j)*·)
  apply valueEq ny
  intro a ha b hb
  simp [put,show b≠i by grind]

#print axioms headChar
#print axioms headCo
end Switch
