import BridgeSum
import BridgeComplex
import HighScale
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

def Summed (f : Nat → C R) (u : C R) :=
  ∀ e, 0<e → ∃ n, ∀ m, n≤m → mag (u-total f m)<e

def Absolute (f : Nat → C R) :=
  ∃ A, ∀ n, partialSum (fun i => mag (f i)) n ≤ A

theorem Summed.limit (a : Summed f u) : Limit f u := by
  intro e h
  obtain ⟨n,t⟩ := a _ h
  exact ⟨n,t n (by omega)⟩

theorem nonnegSum {m : Nat → R} (hc : CompleteUnit R)
    (h : ∀ i, 0≤m i) (u : ∀ n, partialSum m n≤A) : ∃ a, High.Sum m a := by
  have k := u 0
  rw [partialSum] at k
  obtain ⟨a,q,l⟩ := High.boundedLub hc (fun x => ∃ n, partialSum m n=x)
    ⟨0,rfl⟩ (show 0<A+1 by grind) (by
      rintro x ⟨i,rfl⟩
      exact ⟨Count.sum_nn (fun j _ => h j),by have := u i; grind⟩)
  exact ⟨a,fun i => q _ ⟨i,rfl⟩,fun c r => l c (by rintro _ ⟨i,rfl⟩; exact r i)⟩

theorem coordinates (u : C R) :
    (-mag u≤u.re ∧ u.re≤mag u) ∧ (-mag u≤u.im ∧ u.im≤mag u) := by
  have l := magSq u
  have := sq_nonneg (a:=u.re)
  have := sq_nonneg (a:=u.im)
  have t := magNN u
  have := sq_le (a:=-u.re) t (by grind)
  have := sq_le (a:=-u.im) t (by grind)
  have := sq_le (a:=u.re) t (by grind)
  have := sq_le (a:=u.im) t (by grind)
  grind

theorem coordSum (z : C R → R) (j : ∀ u, -mag u≤z u ∧ z u≤mag u)
    (hc : CompleteUnit R) (k : ∀ n, partialSum (fun i => mag (f i)) n ≤ A)
    (v : ∀ n, partialSum (fun i => z (f i)) n=z (total f n)) :
    ∃ x, ∀ e, 0<e → ∃ n, ∀ m, n≤m → -e≤x-z (total f m) ∧ x-z (total f m)≤e := by
  let g := fun i => mag (f i)+z (f i)
  have nn : ∀ i, 0≤g i := by intro i; unfold g; have := j (f i); grind
  have b : ∀ n, partialSum g n ≤ 2*A := by
    intro n
    have r := Count.sum_mono (n:=n) (x:=g) (y:=fun i => 2*mag (f i))
      (by intro i _; unfold g; have := j (f i); grind)
    rw [Count.sum_scale (fun i => mag (f i))] at r
    have := k n
    grind
  have a : ∀ n, partialSum g n=partialSum (fun i => mag (f i)) n+partialSum (fun i => z (f i)) n := by
    intro n
    induction n with
    | zero => simp only [partialSum]; grind
    | succ n ih => simp only [partialSum,ih]; unfold g; grind
  obtain ⟨x,u⟩ := nonnegSum hc nn b
  obtain ⟨y,l⟩ := nonnegSum hc (fun i => magNN (f i)) k
  refine ⟨x-y,?_⟩
  intro e he
  obtain ⟨i,t⟩ := u.approx nn he
  obtain ⟨j,s⟩ := l.approx (fun _ => magNN _) he
  refine ⟨i+j,?_⟩
  intro m hm
  have := t m (by omega)
  have := s m (by omega)
  have := u.1 m
  have := l.1 m
  have d := a m
  rw [v] at d
  grind

theorem quarter (he : 0<e) : ∃ d, 0<d ∧ 4*d=e := by
  have q : (0:R)<4 := by grind
  refine ⟨e*4⁻¹,mul_pos he (inv_pos_iff.mpr q),?_⟩
  have := Field.inv_mul_cancel (a:=(4:R)) (by grind)
  grind

theorem inBox (h : 0<e) (a : -e≤u.re ∧ u.re≤e) (b : -e≤u.im ∧ u.im≤e) :
    mag u≤2*e := by
  apply sq_le (by grind)
  rw [magSq]
  have := mul_nonneg (show 0≤e-u.re by grind) (show 0≤e+u.re by grind)
  have := mul_nonneg (show 0≤e-u.im by grind) (show 0≤e+u.im by grind)
  have := sq_nonneg (a:=e)
  grind

theorem Absolute.existsSum (b : Absolute f) (hc : CompleteUnit R) :
    ∃ u, Summed f u := by
  obtain ⟨A,h⟩ := b
  obtain ⟨x,a⟩ := coordSum C.re (fun u => (coordinates u).1) hc h (by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [partialSum,total,ih]; rfl)
  obtain ⟨y,d⟩ := coordSum C.im (fun u => (coordinates u).2) hc h (by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [partialSum,total,ih]; rfl)
  refine ⟨⟨x,y⟩,?_⟩
  intro e he
  obtain ⟨s,j,k⟩ := quarter he
  obtain ⟨i,l⟩ := a s j
  obtain ⟨m,v⟩ := d s j
  exact ⟨i+m,fun n p => lt_of_le_of_lt (inBox j (l n (by omega)) (v n (by omega))) (by grind)⟩

#print axioms Absolute.existsSum

end Bridge
