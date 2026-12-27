import OpticPhysical
import OpticJump
import OpticTerminal
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
/-- A finite solution joining a given terminal reflection. The function
pair F,G gives value and negative physical derivative. The free phase
T is normalized to one at the right, with left value W. -/
def Run (f : Stage R) (z W U : C R) : Nat → R → R → C R → C R → Prop
  | 0,l,a,u,v => Matched z l u (real a*v) U
  | k+1,l,a,u,v =>
    ∃ (L : R) (σ b ρ : R → R) (F G T : R → C R), Profile L σ b ρ ∧
      (1+f.coeff)*l=(1-f.coeff)*b 0 ∧ (1+f.coeff)*a=(1-f.coeff)*ρ 0 ∧
      CP L F (fun t => real 0-G t) ∧
      CP L G (fun t => real (σ t^2)*(real 1-z*z)*F t) ∧
      CP L T (fun t => real (2*σ t)*z*T t) ∧
      T 0=W ∧ T L=real 1 ∧ F 0=u ∧ G 0=v ∧
      Run f.next z W U k (b L) (ρ L) (F L) (G L)
variable {f : Stage R}
theorem Run.matched (p : Run f z W U k l a u v) (hc : CompleteUnit R)
    (m : f.Good n) (h : 0≤z.re) (e : mag W≤1) (r : mag U≤1) :
    Matched z l u (real a*v) (f.path k W U) := by
  induction k generalizing f l a u v with
  | zero => exact p
  | succ k ih =>
    rw [Run] at p
    obtain ⟨L,σ,b,ρ,F,G,T,pr,j1,j2,i,j,t,s0,sL,rfl,rfl,next⟩ := p
    let V := f.next.path k W U
    have y : mag (W*V)≤1 := by
      have := cprod e (m.step.disk e k r)
      unfold V;grind
    have id := ih next m.step
    have q : CP L (fun x => T x*V) (fun x => real (2*σ x)*z*(T x*V)) := by
      apply (t.times (CP.const hc V) hc).change
      intro _ _ _
      apply Bridge.ext <;> simp <;> grind
    have d := (pr.layer hc i j).transfer hc h q (by
      rw [sL,show real 1*V=V by apply Bridge.ext <;> simp <;> grind]
      exact id)
    rw [s0] at d
    exact jump m.tiny y j1 j2 d

theorem Run.entrance (p : Run f z W U k l a (real 1) v) (hc : CompleteUnit R)
    (m : f.Good n) (h : 0≤z.re) (e : mag W≤1) (r : mag U<1) :
    real l+real a*v=z*gain (f.path k W U) := by
  have x := p.matched hc m h e (le_of_lt r)
  let Q := f.path k W U
  have b : 0<mag (real 1+Q) := by
    have := m.interior e k r
    have i := floorAdd (real 1) Q
    rw [magReal zero_le_one] at i
    unfold Q at *;grind
  apply Pole.cancel b
  change (real l+real a*v)*(real 1+Q)=z*gain Q*(real 1+Q)
  rw [show z*gain Q*(real 1+Q)=z*(gain Q*(real 1+Q)) by apply Bridge.ext <;> simp <;> grind,
    gain,Pole.times b]
  have j := congrArg C.re x
  have i := congrArg C.im x
  simp only [minusMode,plusMode,addRe,addIm,subRe,subIm,mulRe,mulIm,realRe,realIm] at j i
  unfold Q
  apply Bridge.ext <;> simp <;> grind
#print axioms Run.entrance
end Optical
