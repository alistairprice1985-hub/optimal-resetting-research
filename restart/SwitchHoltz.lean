import SwitchFull
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b x y c e : R} {n k d : Nat}
open Degree FirstStep Permutations Transient
variable {H : Mat R} {xs ys : List Nat} {p : Nat → R → R} {t r : R} {i : Nat}

variable {q z : P R} {A : Matrix R}

/-- Binomially normalized Newton inequalities in ordinary derivatives. -/
def Strong (q : P R) (n : Nat) (x : R) :=
  ∀ i, i<n → ((n:R)-i)*q.d i x*q.d (i+2) x ≤ ((n:R)-i-1)*q.d (i+1) x*q.d (i+1) x

def Quant (q z : P R) (n : Nat) (x : R) :=
  ∀ i, i<n → (n:R)*q.d i x*q.d i x ≤
    ((n:R)-i)*(q.d i x*z.d (i+1) x-q.d (i+1) x*z.d i x)

theorem diffNat {i n : Nat} (l : i<n) : 0<(n:R)-i := by
  have e : n=i+(n-i-1+1) := by omega
  have a := congrArg (fun j : Nat => (j:R)) e
  simp only [Semiring.natCast_add] at a
  rw [show ((1:Nat):R)=1 from Semiring.natCast_one] at a
  have := P.natBound (R:=R) (n-i-1)
  grind

theorem quantStep (h : ∀ y, z.val y=(y+a)*q.val y-f y)
    (u : Below q n x f) (v : Strong q n x) : Quant q z (n+1) x := by
  obtain ⟨r,rfl,k,_,_⟩ := u
  intro i l
  have p := diffNat (R:=R) l
  have b := mul_le_mul_of_nonneg_left (k i) (le_of_lt p)
  cases i with
  | zero =>
    rw [z.shiftD q r a h]
    simp only [P.vals,Semiring.natCast_zero] at b ⊢
    rw [h]; grind
  | succ i =>
    rw [z.shiftD q r a h (i+1),z.shiftD q r a h i]
    have c := mul_le_mul_of_nonneg_left (v i (by omega))
      (le_of_lt (diffNat (R:=R) (show 0<i+1 by omega)))
    simp only [Semiring.natCast_succ,Semiring.natCast_zero] at b c ⊢
    grind

theorem totalConst (xs : List Nat) (v : R) : total xs (fun _ => v)=(xs.length:R)*v := by
  induction xs with
  | nil => rw [total,List.length_nil,Semiring.natCast_zero]; grind
  | cons _ xs ih => rw [total,ih,List.length_cons,Semiring.natCast_succ]; grind

theorem quantAggregate (xs : List Nat) (g h : Nat → R) (b u v w : R)
    (l : u=total xs g) (m : v=total xs h)
    (z : ∀ i∈xs, (xs.length:R)*g i*g i ≤ b*(g i*u-h i*w)) :
    u*u ≤ b*(u*u-v*w) := by
  cases xs with
  | nil => rw [l,m,total,total]; grind
  | cons i xs =>
    let n : R := ((i::xs).length:R)
    have p : 0<n := by
      have := diffNat (R:=R) (show 0<(i::xs).length by simp)
      rw [Semiring.natCast_zero] at this; unfold n; grind
    have q := totalLE (xs:=i::xs)
      (fun j => (-u*u)+(2*n*u)*g j) (fun j => (n*b*u)*g j+(-(n*b*w))*h j) (by
        intro j hj
        have t := mul_le_mul_of_nonneg_left (z j hj) (le_of_lt p)
        have := sq_nonneg (a:=n*g j-u)
        unfold n at *
        grind)
    rw [plus,plus,totalConst,FirstStep.scale,FirstStep.scale,FirstStep.scale,←l,←m] at q
    apply (mul_le_mul_iff_of_pos_left p).mp
    unfold n at *; grind

theorem Generator.quant (v : Generator xs A) (xp : 0<x) (hi : i∈xs)
    (h : Strong (characteristic (xs.erase i) A) (xs.erase i).length x) :
    Quant (characteristic (xs.erase i) A) (characteristic xs A) xs.length x := by
  let ys := xs.erase i
  have e : xs.Perm (i::ys) := List.perm_cons_erase hi
  have eq : xs.length=ys.length+1 := e.length_eq
  have nd := e.nodup_iff.mp v.nd
  have no := (List.nodup_cons.mp nd).1
  have tail := (v.erase hi).family xp
  have sub (j : Nat) (hj : j∈ys) : j∈xs := List.erase_subset hj
  have neg (j : Nat) (hj : j∈ys) : 0 ≤ -A i j := by
    have := v.off i hi j (sub _ hj) (by grind); grind
  have u (j : Nat) (hj : j∈ys) : 0 ≤ -A j i := by
    have := v.off j (sub _ hj) i hi (by grind); grind
  have z := Below.sum ys (fun j y => (-A i j)*co ys A (fun k => -A k i) j y)
    (fun j hj => (tail.columns _ hj _ u).times (neg _ hj))
  rw [eq]
  apply quantStep (a:=A i i) _ z h
  intro y
  rw [charPerm v.nd e]
  exact headChar nd A y

theorem Generator.strong (v : Generator xs A) (xp : 0<x) :
    Strong (characteristic xs A) xs.length x := by
  suffices h : ∀ n, ∀ ys : List Nat, Generator ys A → ys.length≤n →
      Strong (characteristic ys A) ys.length x from h xs.length xs v (le_refl _)
  intro n
  induction n with
  | zero => intro ys u len i l; omega
  | succ n ih =>
    intro ys u len j l
    let D := characteristic ys A
    let G := fun i => characteristic (ys.erase i) A
    have r := quantAggregate ys (fun i => (G i).d j x) (fun i => (G i).d (j+1) x)
      ((ys.length:R)-j) (D.d (j+1) x) (D.d (j+2) x) (D.d j x)
      (minorSum u.nd A j x) (minorSum u.nd A (j+1) x) (by
        intro i hi
        exact u.quant xp hi (ih _ (u.erase hi) (by rw [List.length_erase_of_mem hi]; omega)) j l)
    unfold D at r; grind

theorem holtz (v : Generator xs A) : Strong (characteristic xs A) xs.length 0 := by
  intro i l
  let p := characteristic xs A
  have e (i : Nat) : Expr (p.d i) := (p.jet i).poly
  have u := rightLimit ((((Expr.const ((xs.length:R)-i)).mul (e i)).mul (e (i+2))).sub
    (((Expr.const ((xs.length:R)-i-1)).mul (e (i+1))).mul (e (i+1)))) (by
      intro x xp
      have := v.strong xp i l
      unfold p; grind)
  unfold p at u; grind

#print axioms holtz
end Switch
