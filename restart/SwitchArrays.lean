import SwitchNewton
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b x y c e : R} {n k : Nat}
open Degree FirstStep Permutations Transient
variable {H : Mat R} {xs ys : List Nat} {p : Nat → R → R} {t r : R} {i : Nat}

variable {p₁ q₁ t₁ : P R}

namespace P
noncomputable def d (p : P R) (i : Nat) (x : R) := (p.jet i).val x

theorem vals (p : P R) : p.d 0=p.val := rfl
theorem dDiff (p : P R) (i : Nat) : Diff (p.d i) (p.d (i+1)) := (p.jet i).diff

theorem addD (p q t : P R) (w : ∀ x, p.val x=q.val x+t.val x) (i : Nat) :
    ∀ x, p.d i x=q.d i x+t.d i x := by
  induction i with
  | zero => exact w
  | succ i ih =>
    have h := p.dDiff i
    rw [funext ih] at h
    exact h.unique ((q.dDiff i).add (t.dDiff i))

theorem scaleD (p q : P R) (c : R) (w : ∀ x, p.val x=c*q.val x) (i : Nat) :
    ∀ x, p.d i x=c*q.d i x := by
  induction i with
  | zero => exact w
  | succ i ih =>
    have h := p.dDiff i
    rw [funext ih] at h
    intro x; have := h.unique ((Diff.const c).mul (q.dDiff i)) x; grind

theorem subD (p q t : P R) (w : ∀ x, p.val x=q.val x-t.val x) (i : Nat) :
    ∀ x, p.d i x=q.d i x-t.d i x := by
  induction i with
  | zero => exact w
  | succ i ih =>
    have h := p.dDiff i
    rw [funext ih] at h
    exact h.unique ((q.dDiff i).sub (t.dDiff i))

theorem shiftD (p q t : P R) (a : R) (w : ∀ x, p.val x=(x+a)*q.val x-t.val x) (i : Nat) :
    ∀ x, p.d (i+1) x=(x+a)*q.d (i+1) x+((i:R)+1)*q.d i x-t.d (i+1) x := by
  let z : P R := ⟨_,Expr.id.mul q.poly⟩
  let g : P R := ⟨_,(Expr.const a).mul q.poly⟩
  let b : P R := ⟨_,z.poly.add g.poly⟩
  intro x
  rw [p.subD b t (by intro x; rw [w]; unfold b g z; dsimp; grind),
    b.addD z g (fun _ => rfl),g.scaleD q a (fun _ => rfl)]
  have e : z.d (i+1) x=x*q.d (i+1) x+((i:R)+1)*q.d i x :=
    productJet q z (fun _ => rfl) i x
  rw [e]; grind

theorem zeroD (p : P R) (h : ∀ x, p.val x=0) (i : Nat) : ∀ x, p.d i x=0 := by
  induction i with
  | zero => exact h
  | succ i ih =>
    have a := p.dDiff i
    rw [funext ih] at a
    exact a.unique (Diff.const 0)

theorem totalD (xs : List Nat) (p : P R) (q : Nat → P R)
    (h : ∀ x, p.val x=total xs (fun j => (q j).val x)) (i : Nat) :
    ∀ x, p.d i x=total xs (fun j => (q j).d i x) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    have a := p.dDiff i
    rw [funext ih] at a
    have s (ys : List Nat) : Diff (fun x => total ys (fun j => (q j).d i x))
        (fun x => total ys (fun j => (q j).d (i+1) x)) := by
      induction ys with
      | nil => exact Diff.const 0
      | cons j ys b => exact ((q j).dDiff i).add b
    exact a.unique (s xs)
end P

structure Size (q : P R) (n : Nat) (x : R) : Prop where
  pos : ∀ i, i≤n → 0<q.d i x
  van : ∀ i, n<i → q.d i x=0

theorem Size.nonneg (v : Size q₁ n x) (i : Nat) : 0≤q₁.d i x := by
  by_cases a : i≤n
  · exact le_of_lt (v.pos _ a)
  rw [v.van _ (by omega)]; grind

def Interlace (p q : P R) (x : R) :=
  ∀ i, p.d (i+1) x*q.d i x ≤ p.d i x*q.d (i+1) x

def Curvature (p : P R) (x : R) :=
  ∀ i, p.d (i+2) x*p.d i x ≤ p.d (i+1) x*p.d (i+1) x

def Below (q : P R) (n : Nat) (x : R) (f : R → R) :=
  ∃ p : P R, p.val=f ∧ Interlace p q x ∧
    (∀ i, 0≤p.d i x) ∧ ∀ i, n<i → p.d i x=0

theorem Size.self (v : Size q₁ n x) : Below q₁ n x q₁.val :=
  ⟨q₁,rfl,fun _ => by grind,v.nonneg,v.van⟩

namespace Below

theorem zero (q : P R) (n : Nat) (x : R) : Below q n x (fun _ => 0) := by
  let p : P R := ⟨_,Expr.const 0⟩
  have e := p.zeroD (fun _ => rfl)
  exact ⟨p,rfl,fun i => by rw [e,e]; grind,fun i => by rw [e]; grind,fun i _ => e i _⟩

theorem add (u : Below q₁ n x f) (v : Below q₁ n x g) : Below q₁ n x (fun y => f y+g y) := by
  obtain ⟨p,rfl,h,a,b⟩ := u
  obtain ⟨r,rfl,k,c,d⟩ := v
  let t : P R := ⟨_,p.poly.add r.poly⟩
  have e := t.addD p r (fun _ => rfl)
  refine ⟨t,rfl,?_,?_,?_⟩
  · intro i; rw [e,e]; have := h i; have := k i; grind
  · intro i; rw [e]; have := a i; have := c i; grind
  intro i l; rw [e,b i l,d i l]; grind

theorem times (u : Below q₁ n x f) (cp : 0≤c) : Below q₁ n x (fun y => c*f y) := by
  obtain ⟨p,rfl,h,a,b⟩ := u
  let t : P R := ⟨_,(Expr.const c).mul p.poly⟩
  have e := t.scaleD p c (fun _ => rfl)
  refine ⟨t,rfl,?_,?_,?_⟩
  · intro i; rw [e,e]; have := mul_le_mul_of_nonneg_left (h i) cp; grind
  · intro i; rw [e]; exact mul_nonneg cp (a i)
  intro i l; rw [e,b i l]; grind

theorem sum (xs : List Nat) (u : Nat → R → R) (v : ∀ i∈xs, Below q₁ n x (u i)) :
    Below q₁ n x (fun y => total xs (fun j => u j y)) := by
  induction xs with
  | nil => exact zero _ _ _
  | cons j xs ih => exact (v j (by simp)).add (ih (fun _ l => v _ (by simp [l])))

theorem trans (u : Below q₁ n x f) (a : Size q₁ n x) (b : Size t₁ (n+1) x)
    (h : Interlace q₁ t₁ x) : Below t₁ (n+1) x f := by
  obtain ⟨p,rfl,j,z,w⟩ := u
  refine ⟨p,rfl,?_,z,fun i l => w _ (by omega)⟩
  intro i
  by_cases r : i≤n
  · apply (mul_le_mul_iff_of_pos_left (a.pos i r)).mp
    have := mul_le_mul_of_nonneg_right (j i) (b.nonneg i)
    have := mul_le_mul_of_nonneg_left (h i) (z i)
    grind
  rw [w i (by omega),w (i+1) (by omega)]; grind

end Below

theorem minorStep (h : ∀ y, t₁.val y=(y+a)*q₁.val y-f y)
    (u : Below q₁ n x f) (v : Curvature q₁ x) : Interlace q₁ t₁ x := by
  obtain ⟨p,rfl,k,_,_⟩ := u
  intro i
  cases i with
  | zero =>
    rw [t₁.shiftD q₁ p a h,Semiring.natCast_zero]
    have := k 0
    simp only [P.vals] at this ⊢
    rw [h]; have := sq_nonneg (a:=q₁.val x); grind
  | succ i =>
    rw [t₁.shiftD q₁ p a h (i+1),t₁.shiftD q₁ p a h i,Semiring.natCast_succ]
    have := mul_le_mul_of_nonneg_left (v i) (show 0≤(i:R)+1 by have := P.natBound (R:=R) i; grind)
    have := k (i+1)
    have := sq_nonneg (a:=q₁.d (i+1) x)
    grind

#print axioms minorStep
end Switch
