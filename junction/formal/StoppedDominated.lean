import StoppedSurvival
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Stopped
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e r s t u v x y z h l B C D X Y K L M : R} {i j k n m : Nat}
variable {f g F G S : R → R}

open Short.Vol Short.RI Arbor
variable {W U V H J T Z A A₀ A₁ X₀ X₁ : Arbor.Tree R}
variable {P Q : Nat → Arbor.Tree R}
variable {ρ : R → R}

variable {V₀ V₁ : Nat → Arbor.Tree R}

theorem plusUnit (p : within L B f) : Nonneg L (pair B f (fun _=>1)) := by
  intro x i;have :=p x i;unfold pair;grind
theorem minusUnit (p : within L B f) :
    Nonneg L (pair B (pair (-2) f f) (fun _=>1)) := by
  intro x i;have :=p x i;unfold pair;grind

theorem Track.dominated (p : Track c b d e h⁻¹ r W P) (q : Track c b d e h⁻¹ r W Q)
    (v : Clock d r h) (w : Q 0=unit R) (a : Size c b d e B (P 0)) (n : Nat) :
    -(B*site Q n)≤site P n ∧ site P n≤B*site Q n := by
  have s:=p.mixIn q v.hc B
  have t:=(p.mixIn p v.hc (-2)).mixIn q v.hc B
  have l:=s.pos v.hc v.base v.charge v.cap v.inv
    (by rw [w];exact ⟨plusUnit a.t,plusUnit a.j,plusUnit a.k,plusUnit a.a⟩) n
  have u:=t.pos v.hc v.base v.charge v.cap v.inv
    (by rw [w];exact ⟨minusUnit a.t,minusUnit a.j,minusUnit a.k,minusUnit a.a⟩) n
  have z:=l.2.2.1 0 ⟨le_refl _,v.base⟩
  have y:=u.2.2.1 0 ⟨le_refl _,v.base⟩
  dsimp only [mix,pair] at z y
  unfold site;grind

theorem siteMix (a : R) (P Q : Nat → Arbor.Tree R) (n : Nat) :
    site (fun i => mix a (P i) (Q i)) n=site P n+a*site Q n := rfl

theorem Track.start (p : Track c b d e h⁻¹ r W P) (v : Clock d r h)
    (l : 0≤B) (w : Size c b d e B (P 0)) (n : Nat) : -B≤site P n ∧ site P n≤B :=
  (p.bounded v l w n).k _ ⟨le_refl _,v.base⟩
#print axioms Track.dominated

end Stopped
