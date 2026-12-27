import WitnessDivide
import WitnessBound
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
open Bridge
namespace Witness
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {N i j : Nat} {L M X Y E W α β : R}

variable [Euclidean R] {f : Map R} {a' : Nat → R} {T : Nat → Map R}

structure Coefficients (f : Map R) (s : R) (N : Nat) (a : Nat → R) : Prop where
  data : ∃ T : Nat → Map R, T 0=f ∧
    (∀ i, i<N → StepAt (T i) (T (i+1)) (real s)) ∧
    (∀ i, i≤N → Germ 3 (T i) (real s)) ∧
    (∀ i, i≤N → a i=(-4*s)^i*(T i (real s)).re)

theorem centerSize (h : Uniform s r B f) : mag (f (real s)) ≤ B := by
  apply h
  change sqn (C.mk s 0-real s) ≤ _
  rw [deltaRad]
  have := sq_nonneg (a:=r)
  unfold rad
  grind

theorem Coefficients.approx (e : Coefficients f s N a') (hc : CompleteUnit R)
    (hr : 0 < r) (l : On s r f) (h : Uniform s r B f)
    (u : 0 < v) (c : r*v=2) (i : Nat) (hi : i≤N) :
    ∃ z, a' i=(-4*s)^i*C.re z ∧ mag z ≤ B*v^i := by
  obtain ⟨T,rfl,steps,germs,val⟩ := e.data
  have bn := le_trans (magNN _) (centerSize h)
  have d : ∀ j, j≤N → ∃ F, At (real s) (fun z => F z=T j z) ∧
      On s r F ∧ Uniform s r (B*v^j) F := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Semiring.pow_zero,Semiring.mul_one]
      exact ⟨T 0,At.all (fun _ => rfl),l,h⟩
    | succ j ih =>
      intro k
      obtain ⟨F,w,t,b⟩ := ih (by omega)
      have a := steps j (by omega)
      have q := tailOn t w a (germs (j+1) k)
      refine ⟨_,tailNear w a,q,tailUniform hc hr q b
        (mul_nonneg bn (High.pow_nn (le_of_lt u) _)) ?_⟩
      rw [Semiring.pow_succ]
      rw [show r*(B*(v^j*v))=(r*v)*(B*v^j) by grind,c]
  obtain ⟨F,w,t,b⟩ := d i hi
  exact ⟨_,val i hi,by rw [←w.here]; exact centerSize b⟩

theorem magRe (u : C R) : Abs u.re (mag u) := by
  have a : u.re^2 ≤ mag u^2 := by
    rw [magSq]
    have := sq_nonneg (a:=u.im)
    grind
  have l := sq_le (magNN u) (a:= -u.re) (by grind)
  exact ⟨by grind,sq_le (magNN _) a⟩

theorem oddScale (p : 0 ≤ s) (j : Nat) : Abs ((-4*s)^j) ((4*s)^j) := by
  induction j with
  | zero => rw [Semiring.pow_zero,Semiring.pow_zero]; exact Abs.ofNonneg zero_le_one (le_refl _)
  | succ j ih =>
    rw [Semiring.pow_succ,Semiring.pow_succ]
    exact ih.mul (by unfold Abs; grind)

theorem Coefficients.cauchy (e : Coefficients f s N a') (hc : CompleteUnit R)
    (hs : 0 < s) (hr : 0 < r) (l : On s r f) (h : Uniform s r B f)
    (c : r*v=8*s) (i : Nat) (hi : i≤N) :
    Abs (a' i) (B*v^i) := by
  let w := 2*r⁻¹
  have p : 0 < w := mul_pos (by grind) (inv_pos_iff.mpr hr)
  have q : r*w=2 := by
    unfold w
    have := Field.mul_inv_cancel (show r≠0 by grind)
    grind
  have d : 4*s*w=v := by
    have f := congrArg (fun t => t*r⁻¹) c
    have := Field.mul_inv_cancel (show r≠0 by grind)
    unfold w
    dsimp only at f
    grind
  obtain ⟨z,x,y⟩ := e.approx hc hr l h p q i hi
  rw [x]
  have a := (oddScale (le_of_lt hs) i).mul ((magRe z).up y)
  exact a.rewrite rfl (by rw [←d,Moments.pow_mul_base (4*s) w i]; grind)

#print axioms Coefficients.cauchy

end Witness
