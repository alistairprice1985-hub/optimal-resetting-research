import OpticComplex
import OpticCompare
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Lattice Short.RI Short.Vol Correct.Barrier
variable {E w w' : R → R} {κ γ ε D : R} {m N : Nat} {js : List (Tile R)}
theorem Certificate.disk (hc : CompleteUnit R) (c : Ready E a h d κ L γ ε m n N)
    (g : Size p m n γ) (i : κ≤z.re) (j : mag z≤L)
    (f : u*(real 1+real d*z)=real d*z-real 1)
    (g0 : V*(real 1+real d)=real d-real 1) (e0 : valP p m V=real 0)
    (mw : mag W=E (-2*(h*d)*z.re)) (pd : 0≤D)
    (p0 : Certificate (synth a p m) N D (E (-2*(h*d))) t k js) (pk : 0<k)
    (l : 1≤mag z) (small : 16*mag W^k≤1)
    {F G A H : R → C R} (core : Fitted B s js w) (tail : ∀ x,0<x → x<s → w' x=B*1024)
    (pb : 0<B) (ls : 0≤s) (phase : ∀ J ∈ js, Phase J z W)
    (sol : Ode z B w (width js+s) F G) (ts : Ode z B w' s A H)
    (a0 : F 0=real 1) (a1 : G (width js+s)=real 0)
    (b0 : A 0=real 1) (b1 : H s=real 0) :
    mag (real 0-G 0-real D*(z*(real 1+valP p m u)-real 1))≤96*mag z*mag W^k+D*ε := by
  obtain ⟨U,q⟩ := core.complexSignal hc phase sol a1 ts tail b0 b1 ls pb
  rw [a0,show real 0-H 0=⟨-(H 0).re,-(H 0).im⟩ by apply Bridge.ext <;> simp <;> grind] at q
  exact p0.complex hc c g i j f g0 e0 mw pd pk (ts.tail hc ls pb tail b1 b0) l small q
theorem Certificate.interval (hc : CompleteUnit R) (c : Ready E a h d κ L γ ε m n N)
    (g : Size p m n γ) (i : 1≤x) (j : x≤L)
    (f : u*(real 1+real d*real x)=real d*real x-real 1)
    (g0 : V*(real 1+real d)=real d-real 1) (e0 : valP p m V=real 0)
    (pd : 0≤D) (p0 : Certificate (synth a p m) N D (E (-2*(h*d))) t k js)
    {F G A H : R → R} {K : R} (core : Fitted B s js w)
    (tail : ∀ x,0<x → x<s → w' x=B*1024) (ls : 1≤s)
    (sol : Edge w (width js+s) r 0 F G) (ts : Trace w' s K r A H)
    (a0 : F 0=1) (a1 : G (width js+s)=0) (eq : r*B=x^2-1) :
    (real D*(real x*(real 1+valP p m u)-real 1)).re-D*ε*(x-1)≤ -G 0 := by
  obtain ⟨U,q⟩ := core.realSignal p0.clock sol a1 ts tail c.exp rfl (by grind) eq
  rw [a0] at q
  have dl := Delay.exp c.exp (s:=2*(h*d)) (by have := mul_pos c.clock.pos c.dp;grind) i
  rw [show -(2*(h*d))= -2*(h*d) by grind] at dl
  have a := p0.low ts ls (by intro z l h;rw [tail z l h];grind) dl q
  have b0 := c.interval hc g g0 e0 i j f
  have cmp {X : C R} (u : mag X≤ε*(x-1)) : -(D*(ε*(x-1)))≤D*X.re := by
    have := mul_le_mul_of_nonneg_left (coordinates X).1.1 pd
    have := mul_le_mul_of_nonneg_left u pd;grind
  have t := cmp b0
  rw [subRe] at t
  rw [approxArm,mulRe,realRe,realIm,realRe] at a
  rw [mulRe,realRe,realIm]
  grind
#print axioms Certificate.disk
#print axioms Certificate.interval
end Optical
