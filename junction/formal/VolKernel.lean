import VolBase
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Vol
open Short.Taylor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {L x m : R} {f g : R → R} {n : Nat}

def wt (w f : R → R) : R → R := fun x => w x*f x

/-- I is ordinary integration from 0 to x on a test class stable under
multiplication by the chosen speed. Only order, linearity and integrals
of powers are required. -/
structure Kernel (L : R) where
  I : Op L
  w : R → R
  speed : ∀ x, Inside L x → 1 ≤ w x
  closed : ∀ {f}, I.good f → I.good (wt w f)
  powers : ∀ (n : Nat) x, Inside L x →
    ((n+1:Nat):R)*I.T (mono n) x=mono (n+1) x

def Kernel.op (k : Kernel L) : Op L where
  T := fun f => k.I.T (k.I.T (wt k.w f))
  good := k.I.good
  poly := k.I.poly
  maps := fun t => k.I.maps (k.I.maps (k.closed t))
  nn := by
    intro g t p
    apply k.I.nn (k.I.maps (k.closed t))
    apply k.I.nn (k.closed t)
    intro x hx
    exact mul_nonneg (le_trans zero_le_one (k.speed _ hx)) (p _ hx)
  compare := by
    intro f g t u v h
    apply k.I.compare (k.I.maps (k.closed u)) (k.I.maps (k.closed v))
    apply k.I.compare (k.closed u) (k.closed v)
    intro x hx
    have z := mul_le_mul_of_nonneg_left (h x hx) (le_trans zero_le_one (k.speed x hx))
    unfold scale wt
    unfold scale at z
    grind
  linear := by
    intro f g h t u v q e
    apply k.I.linear (k.I.maps (k.closed u)) (k.I.maps (k.closed v)) (k.I.maps (k.closed q))
    apply k.I.linear (k.closed u) (k.closed v) (k.closed q)
    intro x hx
    unfold wt
    rw [e x hx]
    grind

variable {k : Kernel L}

theorem primitive (p : k.I.good f) (h : Below L (mono n) (scale m f)) :
    Below L (mono (n+1)) (scale (((n+1:Nat):R)*m) (k.I.T f)) := by
  intro x hx
  have v := k.I.compare (k.I.poly n) p h x hx
  have l := mul_le_mul_of_nonneg_left v (Moments.cast_nn (R:=R) (n+1))
  rw [k.powers n x hx] at l
  unfold scale at l ⊢
  grind

theorem double (p : k.I.good f) (nn : Nonneg L f) (pm : 0 ≤ m)
    (h : Below L (mono n) (scale m f)) :
    Below L (mono (n+2))
      (scale (((n+2:Nat):R)*(((n+1:Nat):R)*m)) (k.op.T f)) := by
  have a : Below L (mono n) (scale m (wt k.w f)) := by
    intro x hx
    have q := mul_le_mul_of_nonneg_right (k.speed x hx) (nn x hx)
    have t := mul_le_mul_of_nonneg_left q pm
    have l := h x hx
    unfold scale at l
    unfold scale wt
    grind
  exact primitive (k:=k) (k.I.maps (k.closed p)) (primitive (k:=k) (k.closed p) a)

theorem powerNN (L : R) (n : Nat) : Nonneg L (mono n) :=
  fun _ hx => High.pow_nn hx.1 n

theorem c1 (k : Kernel L) :
    Below L (mono 2) (scale 2 (iter k.op (mono 0) 1)) := by
  have h : Below L (mono 0) (scale 1 (mono 0)) := by
    intro x _; unfold scale; grind
  have e := double (k:=k) (k.I.poly 0) (powerNN L 0) zero_le_one h
  have t : ((0+2:Nat):R)*(((0+1:Nat):R)*1)=2 := by
    simp only [Semiring.natCast_succ,Semiring.natCast_zero]; grind
  rw [t] at e; exact e

theorem s1 (k : Kernel L) :
    Below L (mono 3) (scale 6 (iter k.op (mono 1) 1)) := by
  have h : Below L (mono 1) (scale 1 (mono 1)) := by
    intro x _; unfold scale; grind
  have e := double (k:=k) (k.I.poly 1) (powerNN L 1) zero_le_one h
  have t : ((1+2:Nat):R)*(((1+1:Nat):R)*1)=6 := by
    simp only [Semiring.natCast_succ,Semiring.natCast_zero]; grind
  rw [t] at e; exact e

theorem c2 (k : Kernel L) :
    Below L (mono 4) (scale 24 (iter k.op (mono 0) 2)) := by
  have e := double (k:=k) (admissible (k.op.poly 0) 1)
    (nn (k.op.poly 0) (powerNN L 0) 1) (by grind) (c1 k)
  have t : ((2+2:Nat):R)*(((2+1:Nat):R)*2)=24 := by
    simp only [Semiring.natCast_succ,Semiring.natCast_zero]; grind
  rw [t] at e; exact e

theorem c3 (k : Kernel L) :
    Below L (mono 6) (scale 720 (iter k.op (mono 0) 3)) := by
  have e := double (k:=k) (admissible (k.op.poly 0) 2)
    (nn (k.op.poly 0) (powerNN L 0) 2) (by grind) (c2 k)
  have t : ((4+2:Nat):R)*(((4+1:Nat):R)*24)=720 := by
    simp only [Semiring.natCast_succ,Semiring.natCast_zero]; grind
  rw [t] at e; exact e

#print axioms c3
#print axioms s1
end Short.Vol
