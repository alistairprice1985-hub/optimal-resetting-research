import WitnessHorner
import WitnessCauchy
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

variable {m : Table R} {T : Nat → Map R}

def line (T : Nat → Map R) (i : Nat) : Plane R :=
  fun x y => (-1:R)^i*(T i ⟨x,y⟩).re

theorem lineEq (e : StepAt (T i) (T (i+1)) (real s)) :
    Near s 0 (fun x _ => line T i x 0=line T i s 0+(s-x)*line T (i+1) x 0) := by
  obtain ⟨d,p,h⟩ := e
  refine ⟨d,p,?_⟩
  intro x y a _
  have l := congrArg C.re (h x 0 a (center p _))
  simp only [addRe,mulRe,subRe,subIm,realRe,realIm] at l
  unfold line
  rw [l,Semiring.pow_succ]
  unfold real
  grind

theorem lineCont (e : Germ 3 (T i) (real s)) :
    Cont (line T i) s 0 := (Cont.const _).mul e.cont.here.1

theorem linePoly {a : SeqR R}
    (e : ∀ i, i<N → StepAt (T i) (T (i+1)) (real s))
    (l : j+n≤N)
    (z : ∀ k, k<n → line T (j+k) s 0 = a k) :
    Near s 0 (fun x _ => line T j x 0-poly s n a 0 x =
      (s-x)^n*(line T (j+n) x 0-a n)) := by
  induction n generalizing j a with
  | zero =>
    apply Near.all
    intro x y
    simp only [poly,Nat.add_zero,if_true,Semiring.pow_zero,Semiring.one_mul]
  | succ n ih =>
    have v := ih (j:=j+1) (a:=fun i => a (i+1)) (by omega) (by
      intro i hi
      rw [show j+1+i=j+(i+1) by omega]
      exact z _ (by omega))
    have w := lineEq (e j (by omega))
    apply (w.and v).imp
    intro x y h
    have b := z 0 (by omega)
    rw [Nat.add_zero] at b
    have c := h.2
    rw [show j+1+n=j+(n+1) by omega] at c
    rw [h.1,b,poly,bump,Semiring.pow_succ]
    dsimp only
    rw [show a 0+(s-x)*line T (j+1) x 0-
        (a 0+(s-x)*poly s n (fun i => a (i+1)) 0 x)=
        (s-x)*(line T (j+1) x 0-poly s n (fun i => a (i+1)) 0 x) by grind,c]
    grind

theorem flatCoeff {h : Plane R} {g : R → R}
    (c : Cont h s 0) (d : OrderBound g s (n+1))
    (e : Near s 0 (fun x _ => g x=(s-x)^n*h x 0)) : h s 0=0 := by
  have k : (h s 0)^2 ≤ 0 := by
    apply flat c.sq
    obtain ⟨δ,C,p,q,u⟩ := d
    obtain ⟨r,v,l⟩ := e
    obtain ⟨t,w,t1,t2⟩ := smaller p v
    refine ⟨t,C,w,q,?_⟩
    intro x px tx
    have a := u (s+x) (by grind) (by grind)
    have b := l (s+x) 0 (by unfold Close; grind) (center v _)
    rw [b,show s-(s+x)=-x by grind,show s+x-s=x by grind,
      Moments.pow_mul_base,Moments.pow_mul_exp,Nat.mul_comm n 2,
      ←Moments.pow_mul_exp,show (-x)^2=x^2 by grind,Moments.pow_mul_exp,
      Nat.mul_comm 2 n,←Moments.pow_mul_exp,Semiring.pow_succ x n] at a
    apply (mul_le_mul_iff_of_pos_left (square (Moments.power_pos px n))).mp
    exact le_trans a (by grind)
  by_cases p : h s 0=0
  · exact p
  exact False.elim ((show ¬0<(h s 0)^2 by grind) (sqnPositive _ p))

#print axioms flatCoeff

end Witness
