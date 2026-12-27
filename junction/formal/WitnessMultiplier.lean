import WitnessShape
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

variable [Euclidean R] {u : Arm R} {z' : C R} {S U : Table R} {f g : Map R}

structure Fast (u : Arm R) (s : R) (N : Nat) : Prop where
  gap : ∀ i, 32*s ≤ u.μ i
  modes : Modes (32*s) u
  tail : ∃ T, Tails u (32*s) (N+3) T
  energy : 32*s*u.jet.v^2 ≤ 1

theorem Fast.shape (h : Fast u s N) (hc : CompleteUnit R) (hs : 0<s) :
    Shape u.response s N := by
  have v := Field.mul_inv_cancel (show (4:R)≠0 by grind)
  obtain ⟨r,p,e⟩ := positiveRoot hc (mul_pos hs (inv_pos_iff.mpr (show (0:R)<4 by grind)))
  have q : 4*r^2=s := by rw [e]; grind
  obtain ⟨T,y⟩ := h.tail
  obtain ⟨d,l⟩ := y.tail 0 r p (fun i _ => by have := h.gap i; grind)
  rw [←y.whole]
  exact ⟨fun z b => (l z (by unfold Bridge.round; grind)).primal⟩

theorem Fast.bound (h : Fast u s N) (hs : 1024000*s=1) (v : mag z'≤13*s) :
    mag (u.response z') ≤ 720 := by
  have ord : ∀ i, 0 < mag (real (u.μ i)+z') ∧
      u.μ i+32*s ≤ 4*mag (real (u.μ i)+z') := by
    intro i
    have g := h.gap i
    have := (magShift (show 0 ≤ u.μ i by grind) z').1
    constructor <;> grind
  obtain ⟨f,p,l⟩ := h.modes.shifted (by grind) (fun i => (ord i).1)
  have cap : u.jet.v ≤ 180 := by
    apply sq_le (by grind)
    have x := mul_le_mul_of_nonneg_left h.energy (show (0:R)≤32000 by grind)
    have e : 32000*(32*s*u.jet.v^2)=u.jet.v^2 := by
      rw [show 32000*(32*s*u.jet.v^2)=(1024000*s)*u.jet.v^2 by grind,hs,Semiring.one_mul]
    rw [e] at x
    grind
  have k : 1*mag (u.response z') ≤ 720 := by
    apply p.bound zero_lt_one
    intro n
    have w : ∀ i, mag (f i)≤4*u.mass i := by
      intro i
      obtain ⟨k,b⟩ := ord i
      apply (mul_le_mul_iff_of_pos_right k).mp
      rw [l]
      have := mul_le_mul_of_nonneg_right b (h.modes.spectral.mass i)
      grind
    have a := Count.sum_mono (n:=n) (x:=fun i => mag (f i)) (y:=fun i => 4*u.mass i)
      (fun i _ => w i)
    rw [Count.sum_scale] at a
    have := h.modes.spectral.val.1 n
    grind
  grind

def response (f g : Map R) (u : Arm R) : Map R :=
  fun z => f z+z*g z*u.response z

structure Multiplier (U : Table R) (s : R) (N : Nat) : Prop where
  data : ∃ f g u B, Entire f ∧ Entire g ∧ Fast u s N ∧
    Major (fun z => f z-real 1) (13*s) B ∧ 100*B ≤ 1 ∧
    Major g (13*s) 4 ∧ ∀ x, 0<x → (response f g u (real x)).re=U 0 x

theorem Multiplier.close (h : Multiplier U s N) (hc : CompleteUnit R)
    (hs : 1024000*s=1) (d : Moments.Ladder U (N+1)) :
    CloseOne s N (scaled s 1 U) := by
  obtain ⟨f,g,u,B,a,b,c,e,l,w,v⟩ := h.data
  have p : 0 < s := by grind
  have q : Shape (response f g u) s N :=
    (shapeEntire a).add (((shapeEntire Entire.id).mul (shapeEntire b)).mul (c.shape hc p))
  apply q.close hc p d v
  intro z hz
  have id : response f g u z-real 1=(f z-real 1)+z*g z*u.response z := by
    unfold response
    apply Bridge.ext <;> simp <;> grind
  rw [id]
  have k := magAdd (f z-real 1) (z*g z*u.response z)
  have y := Count.product (magNN _) (magNN _) hz (w.bound z hz)
  have t := Count.product (magNN (z*g z)) (magNN _)
    (show mag (z*g z)≤13*s*4 by rw [magMul]; exact y) (c.bound hs hz)
  rw [←magMul] at t
  have := e.bound z hz
  grind

structure Segment (S : Table R) (s : R) : Prop where
  data : ∃ f B, Entire f ∧ Major (fun z => f z-real 1) (13*s) B ∧
    16*B≤1 ∧ ∀ x, 0<x → (f (real x)).re=S 0 x

theorem Segment.close (h : Segment S s) (hc : CompleteUnit R) (hs : 0<s)
    (d : Moments.Ladder S (N+1)) : CloseOne s N (scaled s 1 S) := by
  obtain ⟨f,B,a,b,l,e⟩ := h.data
  exact (shapeEntire a).close hc hs d e (fun z hz => by have := b.bound z hz; grind)

#print axioms Multiplier.close

end Witness
