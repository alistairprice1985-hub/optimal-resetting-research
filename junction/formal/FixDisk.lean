import WitnessInverse
import DiskMax
import TaperBook
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q : R → R} {S : R → Prop}
variable {F G : Map R} {o p : C R}

namespace Correction

theorem divided (orig : Germ (n+1) F o) :
    ∃ G : Map R, (∀ z, F z=F o+(z-o)*G z) ∧
      ∀ z, Germ (n+1) F z → Germ n G z := by
  classical
  obtain ⟨g,h,w⟩ := orig
  let D := fun z => Witness.recip (z-o)*(F z-F o)
  let Q := fun z => if z=o then g z else D z
  refine ⟨Q,?_,?_⟩
  · intro z
    by_cases j : z=o
    · subst z; apply Bridge.ext <;> simp <;> grind
    have t : (z-o)*D z=F z-F o := by
      have v : (z-o)*D z=((z-o)*Witness.recip (z-o))*(F z-F o) := by
        unfold D; apply Bridge.ext <;> simp <;> grind
      rw [v,Witness.recipMul (nonzero_sq j)]
      apply Bridge.ext <;> simp <;> grind
    simp only [Q,if_neg j,t]; apply Bridge.ext <;> simp <;> grind
  intro z r
  by_cases j : z=o
  · subst z; apply Witness.germEq w
    unfold StepAt at h
    apply h.imp
    intro v b
    by_cases t : v=o
    · simp [Q,t]
    have c : F v-F o=(v-o)*g v := by
      rw [b]; apply Bridge.ext <;> simp <;> grind
    simp only [Q,if_neg t,D,c,Witness.mulLeft (nonzero_sq t)]
  have t : Germ n (fun v => v-o) z := Germ.id.sub (Germ.const _)
  have b : Germ n D z := ((Witness.recipGerm (nonzero_sq j)).comp (g:=fun u => u-o) (u:=z) t).mul
    (r.down.sub (Germ.const _))
  apply Witness.germEq b
  have v : At z (fun u => 0<sqn (u-o)) :=
    (Smooth0.id.sub (Smooth0.const o)).squared.lower (nonzero_sq j)
  apply v.imp
  intro u p
  have e : u≠o := by
    intro a; subst u
    simp only [sqn,subRe,subIm] at p; grind
  simp [Q,e]

theorem maximum (hc : CompleteUnit R) (p : 0<r) (v : 0≤B)
    (h : ∀ z,mag z≤r → Germ 3 F z)
    (edge : ∀ z,mag z=r → mag (F z)≤B) :
    ∀ z,mag z≤r → mag (F z)≤B := by
  have a (x y : R) (l : rad 0 x y≤r^2) : Germ 3 F (C.mk x y) :=
    h _ (sq_le (le_of_lt p) (by rw [magRad]; exact l))
  have t : Regular 0 r (sq F) :=
    ⟨fun x y l => (a x y l).cont.here.squared,fun x y l => (a x y (le_of_lt l)).hol.jet⟩
  have b (x y : R) (l : rad 0 x y=r^2) : sq F x y≤B^2 := by
    have j : mag (C.mk x y)=r := sq_eq (magNN _) (le_of_lt p) (by rw [magRad,l])
    have e := edge _ j
    have s := mulWeak (magNN _) (magNN _) e e
    change sqn (F (C.mk x y))≤B^2
    unfold sqn; rw [←magSq]; grind
  rintro ⟨x,y⟩ l
  have q : rad 0 x y≤r^2 := by
    have := mulWeak (magNN _) (magNN _) l l
    rw [←magRad]; grind
  apply sq_le v; rw [magSq]
  exact maxPrinciple (f:=sq F) (x:=x) (y:=y) (B:=B^2) hc p t sq_nonneg b q

#print axioms divided
#print axioms maximum
end Correction
end Optical.Taper
