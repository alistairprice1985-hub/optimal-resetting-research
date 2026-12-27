import BridgeSeries
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable [Euclidean R] {u q U V : C R} {f g : Nat → C R}

theorem magIdent (v : C R) : mag (v-v)=0 := by
  rw [show v-v=real 0 by apply ext <;> simp <;> grind]
  exact magReal (le_refl _)

theorem magOnly (v : C R) (e : mag v≤0) : v=real 0 := by
  have t := coordinates v
  apply ext <;> simp <;> grind

theorem Summed.unique (a : Summed f u) (b : Summed f q) : u=q := by
  by_cases p : 0<mag (u-q)
  · obtain ⟨e,h,k⟩ := quarter p
    obtain ⟨i,j⟩ := a e h
    obtain ⟨m,n⟩ := b e h
    have l := j (i+m) (by omega)
    have y := n (i+m) (by omega)
    have d := magSub (u-total f (i+m)) (q-total f (i+m))
    rw [show u-total f (i+m)-(q-total f (i+m))=u-q by apply ext <;> simp <;> grind] at d
    grind
  have := magOnly (u-q) (by grind)
  have := congrArg C.re this
  have := congrArg C.im (magOnly (u-q) (by grind))
  apply ext <;> simp at * <;> grind

theorem Summed.eq (a : Summed f u) (e : ∀ i, f i=g i) : Summed g u := by
  rw [←funext e]; exact a

theorem Summed.add (a : Summed f u) (b : Summed g q) :
    Summed (fun i => f i+g i) (u+q) := by
  have t (n : Nat) : total (fun i => f i+g i) n=total f n+total g n := by
    induction n with
    | zero => simp only [total]; apply ext <;> simp <;> grind
    | succ n ih =>
      simp only [total,ih]
      apply ext <;> simp <;> grind
  intro e he
  obtain ⟨d,h,k⟩ := quarter he
  obtain ⟨i,j⟩ := a d h
  obtain ⟨m,n⟩ := b d h
  refine ⟨i+m,?_⟩
  intro l hl
  have := j l (by omega)
  have := n l (by omega)
  rw [t,show u+q-(total f l+total g l)=(u-total f l)+(q-total g l) by
    apply ext <;> simp <;> grind]
  have := magAdd (u-total f l) (q-total g l)
  grind

theorem posSlice (h : 0<e) (v : 0≤a) : ∃ d, 0<d ∧ a*d<e := by
  have j : 0<a+1 := by grind
  have l := mul_pos h (inv_pos_iff.mpr j)
  have := congrArg (fun x => x*e) (Field.inv_mul_cancel (a:=a+1) (by grind))
  exact ⟨_,l,by grind⟩

theorem Summed.left (a : Summed f u) (v : C R) :
    Summed (fun i => v*f i) (v*u) := by
  have t (n : Nat) : total (fun i => v*f i) n=v*total f n := by
    induction n with
    | zero => simp only [total]; apply ext <;> simp <;> grind
    | succ n ih =>
      simp only [total,ih]
      apply ext <;> simp <;> grind
  intro e he
  obtain ⟨d,h,k⟩ := posSlice he (magNN v)
  obtain ⟨i,j⟩ := a d h
  refine ⟨i,?_⟩
  intro n l
  rw [t,show v*u-v*total f n=v*(u-total f n) by apply ext <;> simp <;> grind,magMul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt (j n l)) (magNN _)) k

theorem totalHead (f : Nat → C R) (n : Nat) :
    total f (n+1)=f 0+total (fun i => f (i+1)) n := by
  induction n with
  | zero => simp only [total]; apply ext <;> simp <;> grind
  | succ n ih =>
    rw [total,ih,show total (fun i => f (i+1)) (n+1) = total (fun i => f (i+1)) n + f (n+1) from rfl]
    apply ext <;> simp <;> grind

theorem Summed.tail (a : Summed f u) :
    Summed (fun i => f (i+1)) (u-f 0) := by
  intro e he
  obtain ⟨n,k⟩ := a e he
  refine ⟨n,?_⟩
  intro m l
  have h := k (m+1) (by omega)
  rw [totalHead] at h
  rw [show u-f 0-total (fun i => f (i+1)) m=u-(f 0+total (fun i => f (i+1)) m) by
    apply ext <;> simp <;> grind]
  exact h

theorem Summed.ofReal {v : Nat → R} (p : ∀ i, 0≤v i) (h : High.Sum v a) :
    Summed (fun i => real (v i)) (real a) := by
  have q (n : Nat) : total (fun i => real (v i)) n=real (partialSum v n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [total,ih,partialSum]; apply ext <;> simp <;> grind
  intro e he
  obtain ⟨s,j,u⟩ := quarter he
  obtain ⟨n,k⟩ := h.approx p j
  refine ⟨n,?_⟩
  intro m w
  have := k m w
  have := h.1 m
  rw [q,show real a-real (partialSum v m)=real (a-partialSum v m) by apply ext <;> simp <;> grind,
    magReal (by grind)]
  grind
#print axioms Summed.tail

end Bridge
