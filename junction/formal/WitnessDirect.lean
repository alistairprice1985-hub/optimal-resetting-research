import WitnessBudget
import WitnessMatch
import WitnessRescale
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

variable [Euclidean R] {m g : Table R} {f : Map R} {h : Nat}

def normalized (K : R) (m : Table R) := resize K⁻¹ K⁻¹ m

theorem normalizeRenewal (p : 1≤K) (v : Moments.Renewal m g) :
    Moments.Renewal (normalized K m) (normalized K g) := by
  intro x px
  have h := v _ (mul_pos (inverseScale p).1 px)
  unfold normalized resize
  simp only [Semiring.pow_zero,Semiring.mul_one]
  have := congrArg (fun y => K⁻¹*y) h
  dsimp only at this
  grind

theorem normalizeLadder (p : 1≤K) (d : Moments.Ladder m n) :
    Moments.Ladder (normalized K m) n :=
  resizeLadder (inverseScale p).1 (inverseScale p).2 _ d

theorem firstAxis (p : 0<K) (e : ∀ x, 0<x → f (real x)=real (-(normalized K m 1 x))) :
    ∀ x, 0<x → real (K^2)*f (real (K*x))=real (-(m 1 x)) := by
  intro x px
  rw [e _ (mul_pos p px),normalized,resizeAt p]
  have := Field.mul_inv_cancel (show K≠0 by grind)
  apply Bridge.ext <;> simp <;> grind

theorem firstCoefficients (hc : CompleteUnit R) (p : 0<s)
    (e : ∀ x, 0<x → f (real x)=real (-(m 1 x))) (d : Moments.Ladder m (N+2))
    (l : Germ (N+3) f (real s)) :
    Coefficients f s N (speed m s) := by
  have v := multLadder (-1) (motion d)
  have q : speed m s=scaled s 1 (mult (-1) (Count.velocity m)) := by
    funext i
    unfold speed scaled mult
    grind
  rw [q]
  apply realCoefficients hc p v _ l
  intro x px
  rw [e _ px,realRe]
  unfold mult Count.velocity
  rw [Semiring.natCast_one]
  grind

def UpperAt (M s : R) :=
  ∃ p u v w x y, 0≤p ∧ p≤2 ∧ 0≤u ∧ u≤2 ∧ 0≤v ∧ v≤2 ∧ 0≤w ∧ w≤4 ∧
    0≤x ∧ 0≤y ∧ s*x^2 ≤ 1 ∧ s*y^2 ≤ 1 ∧ M=p+u*x+v*y+w*s*x*y

theorem UpperAt.cap (v : UpperAt M s) (hs : 32000*s=1) :
    0≤s*M ∧ 8*(s*M)≤1 := by
  obtain ⟨p,u,v,w,x,y,p0,p1,u0,u1,v0,v1,w0,w1,a,b,e,d,rfl⟩ := v
  have l : ∀ z : R, s*z^2 ≤ 1 → z≤180 := by
    intro z h
    apply sq_le (by grind)
    have t := mul_le_mul_of_nonneg_left h (show (0:R)≤32000 by grind)
    rw [←Semiring.mul_assoc,hs,Semiring.one_mul] at t
    grind
  have z : 0≤s := by grind
  have i := Count.product u0 a u1 (l x e)
  have j := Count.product v0 b v1 (l y d)
  have k := Count.product (mul_nonneg w0 z) (mul_nonneg a b)
    (mul_le_mul_of_nonneg_right w1 z) (Count.product a b (l x e) (l y d))
  have nn := mul_nonneg (mul_nonneg w0 z) (mul_nonneg a b)
  have := mul_nonneg u0 a
  have := mul_nonneg v0 b
  have q : 0 ≤ p+u*x+v*y+w*s*x*y ∧ p+u*x+v*y+w*s*x*y ≤ 4000 := by grind
  exact ⟨mul_nonneg z q.1,by have := mul_le_mul_of_nonneg_left q.2 z; grind⟩

structure Direct (m g : Table R) (f : Map R) (K Z a A : R) (n h : Nat) : Prop where
  data : ∃ E L X : R, ∃ k p : Nat,
    Envelope f Z a A E L n (order h p) k p ∧ 32000*a^2=1 ∧
    (∀ x, 0<x → f (real x)=real (-(normalized K m 1 x))) ∧
    Moments.Ladder m (order h p+2) ∧ Moments.Ladder g (order h p) ∧
    UpperAt (normalized K m 0 (a^2)) (a^2) ∧ 128*(4*(a^2)^2*E)≤1 ∧
    Probe (normalized K g) (order h p) (a^2) X ∧ X ≤ 2^h

theorem Direct.detect (d : Direct m g f K Z a A n h) (hc : CompleteUnit R)
    (hk : 1≤K) (ha : 12800≤A) (hd : 1≤D) (eh : (h:R)≤A*D) (v : Moments.Renewal m g) :
    Detection f Z a (A^2*D) n ∧
    ∀ x, 0<x → real (K^2)*f (real (K*x))=real (-(m 1 x)) := by
  obtain ⟨E,L,X,k,p,u,s,r,l,w,y,z,t,j⟩ := d.data
  have q := square u.scale.1
  have i := normalizeLadder hk l
  have a1 : First (normalized K m) (normalized K g) (a^2) E X (order h p) :=
    ⟨truncated i (by omega),normalizeLadder hk w,normalizeRenewal hk v,
      (y.cap s).1,(y.cap s).2,z,t,orderFirst j t.positive p⟩
  have c := firstCoefficients hc q r i u.center
  exact ⟨u.detection ha hd eh (a1.anchor hc q u.positive.2 u.cost.1 c u.smooth),
    firstAxis (by grind) r⟩

#print axioms Direct.detect

end Witness
