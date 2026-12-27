import SwitchTerms
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b x y c e : R} {n k d : Nat}
open Degree FirstStep Permutations Transient
variable {H : Mat R} {xs ys : List Nat} {p : Nat → R → R} {t r : R} {i : Nat}

variable {ms : List (Term R)}

theorem Alt.split (h : Alt (i::xs) ms) (nd : (i::xs).Nodup) (F : Term R → R) :
    total ms F = total (keep ms i) F +
    total xs (fun j => total (keep ms i) (fun m => F (FirstStep.flip i j m))) := by
  let w := fun j (m : Term R) => if m.1 j=i then F m else 0
  have e : total ms F = total ms (fun m => total (i::xs) (fun j => w j m)) := by
    apply congrTotal
    intro m hm
    have p := h.good _ hm
    have j := (mapped nd _ rfl p.1 p.2).symm.subset (show i ∈ i::xs by simp)
    obtain ⟨a,l,z⟩ := List.mem_map.mp j
    rw [single (i::xs) nd a l _ (by
      intro b hb ne
      have q : m.1 b ≠ i := fun k => ne (p.2 b a hb l (k.trans z.symm))
      simp [w,q])]
    simp [w,z]
  rw [e,exchange,total]
  have v : total ms (w i) = total (keep ms i) F := by
    rw [keep,filterTotal]; simp [w]
  rw [v]
  apply congrArg (_+·)
  apply congrTotal
  intro j hj
  have ne : i ≠ j := by have := (List.nodup_cons.mp nd).1; grind
  rw [←perm (h.sign i (by simp) j (by simp [hj]) ne) (w j),FirstStep.map,keep,filterTotal]
  apply congrTotal
  intro m _
  simp [w,FirstStep.flip,Ne.symm ne]

theorem Alt.same (h : Alt xs ms) (nd : xs.Nodup) (F : Term R → R) :
    total ms F = total (terms R xs) F := by
  induction xs generalizing ms F with
  | nil =>
    rw [terms,total,total,h.root F F (by intros; rfl) (by
      intro m hm ne
      exact False.elim (ne (funext (fun k => h.off _ hm k (by simp)))))]
    grind
  | cons i xs ih =>
    obtain ⟨no,n⟩ := List.nodup_cons.mp nd
    rw [h.split nd,(canonical R nd).split nd]
    have u (G : Term R → R) : total (keep ms i) G=total (keep (terms R (i::xs)) i) G :=
      (ih (h.restrict no) n G).trans (ih ((canonical R nd).restrict no) n G).symm
    rw [u F]
    apply congrArg (_+·)
    apply congrTotal
    intro j _
    exact u _

theorem prodPerm (h : xs.Perm ys) (v : Nat → Fn R) (a b : R) :
    prod v xs a b = prod v ys a b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [prod,ih]
  | swap => simp only [prod]; grind
  | trans _ _ i j => exact i.trans j

theorem valuePerm (nd : xs.Nodup) (h : xs.Perm ys) (A : Matrix R) :
    value xs A=value ys A := by
  have u := canonical R nd
  have alt : Alt ys (terms R xs) := by
    refine ⟨fun i hi j hj => u.sign i (h.symm.subset hi) j (h.symm.subset hj),?_,
      fun m hm i hi => u.off m hm i (fun e => hi (h.subset e)),u.root⟩
    intro m hm
    obtain ⟨e,k⟩ := u.good _ hm
    exact ⟨fun i hi => h.subset (e i (h.symm.subset hi)),
      fun i j l r => k i j (h.symm.subset l) (h.symm.subset r)⟩
  unfold value det
  rw [blendTotal,blendTotal,←alt.same (h.nodup_iff.mp nd)]
  apply congrTotal
  intro m _
  unfold piece
  rw [prodPerm h]

#print axioms valuePerm
end Switch
