import WitnessInverse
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

variable {f g F : Map R} {u : C R}

def On (s r : R) (f : Map R) :=
  ∀ z, sqn (z-real s) ≤ r^2 → Germ 3 f z

open Classical in
noncomputable def tail (F g : Map R) (s : R) : Map R := fun z =>
  if 0 < sqn (z-real s) then recip (z-real s)*(F z-F (real s)) else g z

theorem divAlg (p : 0 < sqn u) (v : C R) : u*(recip u*v)=v := by
  have e : u*(recip u*v)=(u*recip u)*v := by apply Bridge.ext <;> simp <;> grind
  rw [e,recipMul p]
  apply Bridge.ext <;> simp <;> grind

theorem tailNear (a : At (real s) (fun z => F z=f z)) (h : StepAt f g (real s)) :
    At (real s) (fun z => tail F g s z=g z) := by
  apply (a.and h).imp
  intro z v
  unfold tail
  split
  · next p =>
    rw [v.1,a.here,v.2]
    rw [show f (real s)+(z-real s)*g z-f (real s)=(z-real s)*g z by
      apply Bridge.ext <;> simp <;> grind]
    exact mulLeft p _
  rfl

theorem tailOn (b : On s r F) (a : At (real s) (fun z => F z=f z))
    (h : StepAt f g (real s)) (p : Germ 3 g (real s)) : On s r (tail F g s) := by
  intro z hz
  by_cases w : z=real s
  · rw [w]
    exact germEq p ((tailNear a h).imp (fun _ e => e.symm))
  have y := nonzero_sq w
  have v := ((Germ.id (n:=3) (u:=z)).sub (Germ.const (real s)))
  have q := (recipGerm y).comp (g:=fun z => z-real s) v
  apply germEq (q.mul ((b z hz).sub (Germ.const (F (real s)))))
  apply (v.cont.here.pull (sqPosNear y)).imp
  intro x hx
  exact (if_pos hx).symm

variable [Euclidean R]

theorem sqMag (z : C R) : sqn z=mag z^2 := (magSq _).symm

theorem deltaRad (s x y : R) : sqn (C.mk x y-real s)=rad s x y := by
  unfold sqn rad
  simp only [subRe,subIm,realRe,realIm]
  grind

theorem On.reg (h : On s r F) : Regular s r (sq F) := by
  have d : ∀ x y, rad s x y ≤ r^2 → Germ 3 F ⟨x,y⟩ :=
    fun x y a => h _ (by rw [deltaRad]; exact a)
  exact ⟨fun x y a => (d x y a).cont.here.squared,fun x y a => (d x y (le_of_lt a)).hol.jet⟩

def Uniform (s r B : R) (f : Map R) :=
  ∀ z, sqn (z-real s) ≤ r^2 → mag (f z) ≤ B

theorem tailUniform (hc : CompleteUnit R) (hr : 0 < r)
    (q : On s r (tail F g s)) (h : Uniform s r B F) (p : 0 ≤ D) (b : 2*B=r*D) :
    Uniform s r D (tail F g s) := by
  have e : mag (F (real s)) ≤ B :=
    h _ (by change sqn (C.mk s 0-real s) ≤ _; rw [deltaRad]; unfold rad; have := square hr; grind)
  have c : ∀ x y, rad s x y=r^2 → sq (tail F g s) x y ≤ D^2 := by
    intro x y d
    let z := C.mk x y
    have l : sqn (z-real s)=r^2 := (deltaRad s x y).trans d
    have v : 0 < sqn (z-real s) := by rw [l]; exact square hr
    have w : mag (z-real s)=r := sq_eq (magNN _) (le_of_lt hr) ((magSq _).trans l)
    have t : (z-real s)*tail F g s z=F z-F (real s) := by
      rw [tail,if_pos v,divAlg v]
    have m : mag (tail F g s z) ≤ D := by
      apply (mul_le_mul_iff_of_pos_left hr).mp
      rw [←b,←w,←magMul,t]
      have := magSub (F z) (F (real s))
      have := h z (by rw [l]; exact le_refl _)
      grind
    rw [←sqnSq,sqMag]
    exact powWeak (magNN _) m 2
  intro z d
  apply sq_le p
  rw [←sqMag]
  exact maxPrinciple (x:=z.re) (y:=z.im) (f:=sq (tail F g s)) hc hr q.reg sq_nonneg c
    (show rad s z.re z.im ≤ _ by rw [←deltaRad]; exact d)

#print axioms tailUniform

end Witness
