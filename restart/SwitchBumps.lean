import SwitchGrid
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.Design
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b x y c e : R} {n k d : Nat}
open FirstStep
variable {X Y : Nat → R} {is : List Nat} {i : Nat} {r s h m : R}
variable {B D τ H : R} {S T : R → Prop} {z : Bool}
variable {j : Site R} {xs ys us : List (Site R)}

def θ (X : Nat → R) (j : Site R) := 3+2*X j.id

def bump (j : Site R) (r : R) := (j.mass*r*r)/((r+j.a)*(r+j.a))

theorem Cube.amp (u : Cube X) (j : Site R) : 3≤θ X j ∧ θ X j≤5 := by
  have := u j.id; unfold θ; grind

theorem linePos (v : Valid j) (rp : 0≤r) : 0<r+j.a := by have := v.ap; grind

theorem denPos (v : Valid j) (rp : 0≤r) : 0<(r+j.a)*(r+j.a) := mul_pos (linePos v rp) (linePos v rp)

theorem bumpId (v : Valid j) (rp : 0≤r) :
    bump j r*((r+j.a)*(r+j.a))=j.mass*r*r := denom (denPos v rp)

theorem bumpNN (v : Valid j) (rp : 0≤r) : 0≤bump j r := by
  apply (mul_le_mul_iff_of_pos_right (denPos v rp)).mp
  rw [bumpId v rp]
  have := mul_nonneg (mul_nonneg (le_of_lt v.mp) rp) rp; grind

theorem bumpCap (v : Valid j) (rp : 0≤r) : bump j r≤j.mass := by
  apply (mul_le_mul_iff_of_pos_right (denPos v rp)).mp
  rw [bumpId v rp]
  have := mul_nonneg (le_of_lt (mul_pos v.mp v.ap)) rp
  have := mul_pos (mul_pos v.mp v.ap) v.ap; grind

theorem bumpStart (v : Valid j) (rp : 0≤r) : bump j r≤j.steep*r*r := by
  apply (mul_le_mul_iff_of_pos_right (denPos v rp)).mp
  rw [bumpId v rp]
  have eq := congrArg (·*(j.a*r*r)) v.sc
  have p := mul_nonneg (mul_nonneg (le_of_lt v.sp) rp) rp
  have := mul_nonneg p (mul_nonneg rp rp)
  have := mul_nonneg p (mul_nonneg rp (le_of_lt v.ap))
  unfold Site.mass; grind

theorem bumpPeak (v : Valid j) : 4*bump j j.a=j.mass := by
  have np := le_of_lt v.ap
  have := bumpId v np
  have u := Minimal.cancel (a:=j.a*j.a) (show j.a*j.a≠0 by have := mul_pos v.ap v.ap; grind)
    (b:=4*bump j j.a-j.mass) (by grind)
  grind

def Window (j : Site R) (r : R) := j.a≤4*r ∧ r≤4*j.a

theorem bumpWindow (v : Valid j) (rp : 0≤r) (h : Window j r) : j.mass≤25*bump j r := by
  apply (mul_le_mul_iff_of_pos_right (denPos v rp)).mp
  have := congrArg (25*·) (bumpId v rp)
  have := mul_nonneg (show 0≤4*r-j.a by have := h.1; grind)
    (show 0≤6*r+j.a by have := v.ap; grind)
  have := mul_le_mul_of_nonneg_left (show (r+j.a)*(r+j.a) ≤ 25*r*r by grind) (le_of_lt v.mp)
  grind

theorem bumpPenalty (v : Valid j) (rp : 0≤r) :
    4*bump j r≤j.c*r ∧ (¬Window j r → 6*bump j r≤j.c*r) := by
  have p := mul_nonneg (le_of_lt v.cp) rp
  have e := bumpId v rp
  unfold Site.mass at e
  constructor
  · apply (mul_le_mul_iff_of_pos_right (denPos v rp)).mp
    have := mul_nonneg p (sq_nonneg (a:=r-j.a)); grind
  intro w
  have z : 0≤(r+j.a)*(r+j.a)-6*r*j.a := by
    unfold Window at w
    by_cases a : j.a≤4*r
    · have := mul_nonneg rp (show 0≤r-4*j.a by grind)
      have := sq_nonneg (a:=j.a); grind
    have := mul_nonneg (le_of_lt v.ap) (show 0≤j.a-4*r by grind)
    have := sq_nonneg (a:=r); grind
  apply (mul_le_mul_iff_of_pos_right (denPos v rp)).mp
  have := mul_nonneg p z; grind

def sumB (xs : List (Site R)) (r : R) := total xs (fun i => bump i r)
def wave (xs : List (Site R)) (X : Nat → R) (r : R) := total xs (fun i => θ X i*bump i r)

theorem bumpSum (v : ValidList xs) (rp : 0≤r) :
    0≤sumB xs r ∧ sumB xs r≤mass xs ∧ sumB xs r≤steep xs*r*r := by
  induction xs with
  | nil => simp only [sumB,mass,steep,total]; grind
  | cons i xs ih =>
    have s := v i (by simp)
    have k := ih (fun _ h => v _ (by simp [h]))
    have := bumpNN s rp
    have := bumpCap s rp
    have := bumpStart s rp
    simp only [sumB,mass,steep,total] at k ⊢
    grind

theorem waveBound (v : ValidList xs) (u : Cube X) (rp : 0≤r) :
    0≤wave xs X r ∧ wave xs X r ≤ 5*sumB xs r := by
  induction xs with
  | nil => simp only [sumB,wave,total]; grind
  | cons i xs ih =>
    have b := bumpNN (v i (by simp)) rp
    have k := ih (fun _ h => v _ (by simp [h]))
    have := mul_le_mul_of_nonneg_right (u.amp i).1 b
    have := mul_le_mul_of_nonneg_right (u.amp i).2 b
    simp only [wave,sumB,total] at k ⊢
    grind

theorem waveLip (v : ValidList xs) (rp : 0≤r) (q : Apart i X Y h) (n : i ∉ ids xs) :
    -(2*h)*sumB xs r ≤ wave xs X r-wave xs Y r ∧ wave xs X r-wave xs Y r≤2*h*sumB xs r := by
  induction xs with
  | nil => simp only [sumB,wave,total]; grind
  | cons j xs ih =>
    obtain ⟨ne,n⟩ := show i≠j.id ∧ i ∉ ids xs by simpa [ids] using n
    have b := bumpNN (v j (by simp)) rp
    have k := ih (fun _ h => v _ (by simp [h])) n
    have := mul_le_mul_of_nonneg_right (q j.id (Ne.symm ne)).1 b
    have := mul_le_mul_of_nonneg_right (q j.id (Ne.symm ne)).2 b
    simp only [sumB,wave,total,θ] at k ⊢
    grind
#print axioms waveLip
end Switch.Design
