import WitnessOperator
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

open Moments
variable {S V U P J G : Table R}

theorem Abs.reduce (h : Abs x B) (p : 0≤c) (q : c≤1) : Abs (c*x) B :=
  (h.scale p).up (by have := mul_le_mul_of_nonneg_right q h.nn; grind)



theorem forceBound (hs : 0<s) (s1 : 4*s≤1)
    (j : Small (scaled s 1 J) N B) (g : Small (scaled s 1 G) N B) :
    Small (scaled s (4*s*(4*s*1)) (fun i x => J i x-G i x)) N (2*B) := by
  intro i hi
  have l := (j i hi).sub (g i hi)
  have p : 0 ≤ 4*s := by grind
  have a := (l.reduce p s1).reduce p s1
  exact a.rewrite (by unfold scaled; grind) (by grind)

theorem initBound (w : Stable (scaled s 1 S) (N+1))
    (v1 : Abs (scaled s 1 V 1) B) :
    Abs (scaled s (4*s*1) (flow S V) 0) (4*B) := by
  have a := w.pos
  have h := w.value
  rw [scaledZero, Semiring.one_mul] at a h
  have p := Count.product (le_of_lt a) (le_of_lt a) h h
  have q := Abs.ofNonneg (sq_nonneg (a:=S 0 s)) (show (S 0 s)^2≤4 by grind)
  rw [scaledZero,flowZero]
  exact (q.mul v1).rewrite (by unfold scaled; grind) rfl

structure Equation (S V J G : Table R) (s B : R) (N : Nat) : Prop where
  sPos : 0<s
  sSmall : 4*s≤1
  coeff : Ladder S (N+1)
  unknown : Ladder V (N+2)
  signal : Ladder J N
  background : Ladder G N
  law : ∀ x, 0<x → J 0 x-G 0 x=operator S V x
  init : Abs (scaled s 1 V 0) B ∧ Abs (scaled s 1 V 1) B

theorem Equation.solve (e : Equation S V J G s B N)
    (w : Stable (scaled s 1 S) (N+1))
    (j : Small (scaled s 1 J) N B) (g : Small (scaled s 1 G) N B) :
    Small (scaled s 1 V) (N+2) (128*B) := by
  have p := e.init.1.nn
  have a := (w.cut (show N≤N+1 by omega)).forward (forceBound e.sPos e.sSmall j g)
  have b : Small (scaled s (4*s*(4*s*1)) (Count.velocity (flow S V))) N (8*B) := by
    intro i hi
    rw [fluxEq e.coeff e.unknown e.signal e.background e.sPos e.law i hi]
    exact (a i hi).up (by grind)
  have t := primitive ((initBound w e.init.2).up (show 4*B≤8*B by grind)) b
  rw [scaledFlow] at t
  have u := w.solve (w.solve t)
  have h := u.up (show 4*(4*(8*B)) ≤ 128*B by grind)
  exact primitive (e.init.1.up (by grind)) h

theorem Equation.recover (e : Equation S V J G s B N)
    (w : Stable (scaled s 1 S) (N+1))
    (j : Small (scaled s 1 J) N B) (g : Small (scaled s 1 G) N B)
    (l : Stable (scaled s 1 U) N) (d : Ladder U N) (p : Ladder P N)
    (v : ∀ x, 0<x → V 0 x=U 0 x*(α*P 0 x)) :
    Small (scaled s α P) N (512*B) := by
  have y := e.solve w j g
  have a : Small (conv (scaled s 1 U) (scaled s α P)) N (128*B) := by
    intro i hi
    rw [scaledMul d p (truncated e.unknown (by omega)) e.sPos v i hi]
    exact y i (by omega)
  exact (l.solve a).up (by grind)

#print axioms Equation.recover

end Witness
