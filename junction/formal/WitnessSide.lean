import WitnessBackground
import WitnessInitial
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

variable [Euclidean R] {S m U P : Table R} {H0 : R} {f : Map R} {h : Nat}

structure Auxiliary (K α β : R) (S m U P : Table R) (s B X H0 : R) (N : Nat) : Prop where
  arm : ArmAt P s
  attach : Multiplier U s N
  path : Segment (segment K S) s
  interval : WideBound (rest K α β S m U P) s B N
  background : rest K α β S m U P 0 s+α=1
  sigma : 1024000*s=1
  alpha : 0<α ∧ α≤1
  beta : 0<β
  Bmin : 65536≤B
  Hmin : 6*B≤(4*s)^2*H0
  sample : Probe P N s X
  derivatives : Moments.Ladder S (N+2) ∧ Moments.Ladder m (N+3) ∧
    Moments.Ladder U (N+3) ∧ Moments.Ladder P (N+3)

theorem Auxiliary.second (u : Auxiliary K α β S m U P s B X H0 N)
    (hc : CompleteUnit R) (hk : 1≤K) (hn : 2≤N) (hy : 0≤H0)
    (cost : 2048*s*X*B*(1+H0)<2^N) :
    Second (segment K S) (side α U P) U P (signal K β S m)
      (rest K α β S m U P) s B X H0 α N := by
  obtain ⟨d,g,l,p⟩ := u.derivatives
  have x := u.sigma
  have hs : 0<s := by grind
  have r := segmentLadder hk d
  have a := u.path.close hc hs r
  have b := u.attach.close hc x (truncated l (by omega))
  have v := smallProduct u.arm x (b.stable hc hs) hn u.Bmin
  have t := scaledInit v u.alpha.1 u.alpha.2
  have q := restLadder hk α β d g l p
  have z := opInit v (smallSegment hc hs a) u.Hmin hs
  refine ⟨⟨hs,by grind,truncated r (by omega),truncated (sideLadder α l p) (by omega),
    truncated (signalLadder hk β d g) (by omega),truncated q (by omega),
    fun _ _ => restLaw _ _ _ _ _ _ _ _,t 0 (by omega),t 1 (by omega)⟩,
    a,b,u.interval.wide hc hs q,truncated p (by omega),truncated l (by omega),
    fun _ _ => sideZero _ _ _ _,⟨u.alpha.1,by have := u.Bmin; grind,hy⟩,
    u.background,?_,u.sample,cost⟩
  unfold side
  rw [multOp]
  exact z.scale (le_of_lt u.alpha.1)

structure Indirect (m S : Table R) (f : Map R) (K Z a A : R) (n h : Nat) : Prop where
  path : Moments.Ladder S n ∧ ∀ x, 0<x → 1≤S 0 x
  data : ∃ (E L X H0 B α β : R) (k p : Nat) (U P : Table R),
    Envelope f Z a A E L n (order h p) k p ∧ 2*E≤1 ∧
    Auxiliary K α β S m U P (a^2) B X H0 (order h p) ∧
    X≤2^h ∧ B≤2^p ∧ 0≤H0 ∧ 1+H0≤2^p ∧
    ∀ x, 0<x → f (real x)=real (signal K β S m 0 x)

theorem Indirect.detect (d : Indirect m S f K Z a A n h) (hc : CompleteUnit R)
    (hk : 1≤K) (ha : 12800≤A) (hd : 1≤D) (eh : (h:R)≤A*D) :
    Detection f Z a (A^2*D) n ∧
    ∃ c, 0<c ∧ ∀ x, 0<x → real c*f (real (K*x))=real (operator S m x) := by
  obtain ⟨E,L,X,H0,B,α,β,k,p,U,P,w,z,u,l,b,y,r,v⟩ := d.data
  have g := u.sigma
  have hK : 0<K := by grind
  have q := u.second hc hk (by unfold order; omega) y
    (orderSide l b r u.sample.positive (by have := u.Bmin; grind) y (by grind))
  have c := signalLadder hk β u.derivatives.1 u.derivatives.2.1
  have j := realCoefficients hc (square w.scale.1) c (fun x px => by rw [v x px,realRe]) w.center
  exact ⟨w.detection ha hd eh (q.anchor hc w.positive.2 z w.cost.1 j w.smooth),
    _,mul_pos (Moments.power_pos hK 3) (inv_pos_iff.mpr u.beta),secondAxis hK u.beta v⟩

#print axioms Indirect.detect

end Witness
