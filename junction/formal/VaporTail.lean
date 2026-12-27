import BackdropTail
import WitnessDivide
import BridgeUnique
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Bridge
namespace Prism.Backdrop
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {μ ω : Nat → R} {s K M δ x y a w : R} {V : R → YLow.Jet R}
  {B D G : Map R} {n : Nat} {u z : C R}
open Witness
theorem vaporTail (s : R) (g : ∀ z,mag z≤288*δ → ∀ j,Germ j B z)
    (d : StepAt B G (real s)) (h : Germ 3 G (real s))
    (l : mag z≤288*δ) (j : Nat) : Germ j (Witness.tail B G s) z := by
  by_cases e : z=real s
  · subst z
    obtain ⟨F,a,b⟩ := g _ l (j+3+1)
    have w : Deriv B (real s) (F (real s)) := ⟨F,a,b.cut (by omega),rfl⟩
    have q : Deriv B (real s) (G (real s)) := ⟨G,d,h,rfl⟩
    have k := w.unique q (At.all (fun _ => rfl))
    have eq : Witness.tail B F s=Witness.tail B G s := by
      funext u
      unfold Witness.tail
      split
      · rfl
      next p =>
        have v : u=real s := by
          by_cases t : u=real s
          · exact t
          exact False.elim (p (nonzero_sq t))
        rw [v,k]
    rw [←eq]
    exact germEq (b.cut (by omega)) ((tailNear (At.all (fun _ => rfl)) a).imp (fun _ v => v.symm))
  have y := nonzero_sq e
  have v := ((Germ.id (n:=j) (u:=z)).sub (Germ.const (real s)))
  have q := (recipGerm y).comp (g:=fun z => z-real s) v
  apply germEq (q.mul ((g z l j).sub (Germ.const (B (real s)))))
  apply (v.cont.here.pull (sqPosNear y)).imp
  intro u hu
  exact (if_pos hu).symm

theorem vaporNear (p : 0<a) (l : a≤64*δ) (v : mag z≤48*δ) :
    sqn (z-real (-a)) ≤ (128*δ)^2 := by
  have m : mag (real (-a))=a := by
    rw [show real (-a)=real 0-real a by apply Bridge.ext <;> simp <;> grind,Pole.magNeg,magReal (le_of_lt p)]
  have := magSub z (real (-a))
  rw [sqMag]
  exact powWeak (magNN _) (by grind) 2

theorem vaporWide (p : 0<a) (l : a≤64*δ)
    (v : sqn (z-real (-a)) ≤ (128*δ)^2) : mag z≤288*δ := by
  have m : mag (real (-a))=a := by
    rw [show real (-a)=real 0-real a by apply Bridge.ext <;> simp <;> grind,Pole.magNeg,magReal (le_of_lt p)]
  have t : mag (z-real (-a))≤128*δ := sq_le (by grind) (by rw [←sqMag];exact v)
  have y := magAdd (z-real (-a)) (real (-a))
  rw [show z-real (-a)+real (-a)=z by apply Bridge.ext <;> simp <;> grind] at y
  grind
#print axioms vaporTail
end Prism.Backdrop
