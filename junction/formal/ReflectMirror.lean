import ReflectWave
import ReflectPrimitive
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Reflect
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {j i n m k l : Nat} {f g F G U J : R → R}
open Moments Short


theorem third (hc : CompleteUnit R) (cp : 0<c) (v : 0<C)
    (n:Nat) (B:R) :
    ¬Three (fun z => quart (2*n) 1 B C (c+z) + quart (2*n) 1 B C (c-z)) := by
  have a := fallPos (R:=R) (n+1)
  have b₀ := fallPos (R:=R) n
  obtain ⟨s,u⟩ : ∃ s:R, s*fall R (n+2)=B := ⟨B/fall R (n+2),by
    have := divSolve a B;grind⟩
  obtain ⟨t,y,h⟩ : ∃ t:R, 0<t ∧ t*fall R (n+2)*fall R (n+1)=C := by
    have q := mul_pos a b₀
    refine ⟨(fall R (n+2)*fall R (n+1))⁻¹*C, mul_pos (inv_pos_iff.mpr q) v,?_⟩
    have := congrArg (fun x:R => C*x) (Field.inv_mul_cancel
      (show fall R (n+2)*fall R (n+1)≠0 by grind));grind
  have j : tri 1 s t c (n+2)=(fun z =>
      quart (2*n) 1 B C (c+z) + quart (2*n) 1 B C (c-z)) := by
    funext x
    unfold tri lift wave quart
    rw [show n+2-1=n+1 by omega,show n+1-1=n by omega,
      show 2*(n+2)=2*n+4 by omega,show 2*(n+1)=2*n+2 by omega,
      Semiring.pow_add (c+x) (2*n) 4,Semiring.pow_add (c-x) (2*n) 4,
      Semiring.pow_add (c+x) (2*n) 2,Semiring.pow_add (c-x) (2*n) 2,←h,←u]
    grind
  rw [←j]
  exact noThree hc cp zero_lt_one y s _

theorem reflectDeriv (hc : CompleteUnit R) (l : 0<s) (d₀ : D f g)
    (t₀ : ¬Three g) (z : f 0=f s) (w : g s=0) :
    ∀ x, s<x → 0<g x ∧ f s<f x := by
  obtain ⟨y,i,j,e⟩ := d₀.rolle hc (le_refl _) l z
  have positive (x:R) (h : s<x) : 0<g x := by
    by_cases r₀ : g x≤0
    · exact False.elim (t₀ ⟨y,s,x,i,j,h,by grind,by grind,r₀⟩)
    grind
  intro x u
  exact ⟨positive x u,d₀.strict hc (le_of_lt l) u (fun t k _ => positive t k)⟩

def mirror (f:R → R) (c x:R) := f (c+x)-f (c-x)
def plus (g:R → R) (c x:R) := g (c+x)+g (c-x)
theorem derivativeMirror (p : Smooth f g) (c:R) : D (mirror f c) (plus g c) := by
  have a := ((p c 1).sub (p c (-1)))
  rw [show (fun x => f (c+1*x)-f (c+ -1*x))=mirror f c by
    funext x;unfold mirror;rw [show c+1*x=c+x by grind,show c+ -1*x=c-x by grind]] at a
  apply a.eq
  intro x _
  unfold plus
  rw [show c+1*x=c+x by grind,show c+ -1*x=c-x by grind];grind

theorem reflection (hc : CompleteUnit R) (u : 0≤t) (l : t<a) (v : 0<C)
    (e : odd (2*i) 1 B C a=odd (2*i) 1 B C t)
    (d₀ : quart (2*i) 1 B C a+quart (2*i) 1 B C t=0) (p : 0<w) :
    0<quart (2*i) 1 B C (a+w)+quart (2*i) 1 B C (t-w) ∧
      odd (2*i) 1 B C (t-w)<odd (2*i) 1 B C (a+w) := by
  let c := (a+t)/2
  let s := (a-t)/2
  have c₀ : 2*c=a+t := divSolve (by grind) _
  have s₀ : 2*s=a-t := divSolve (by grind) _
  have j : c+s=a := by grind
  have k : c-s=t := by grind
  have z := reflectDeriv hc (show 0<s by grind)
    (derivativeMirror (smoothOdd (2*i) 1 B C) c) (third hc (by grind) v i B)
    (by unfold mirror;rw [j,k,e,show c+0=c-0 by grind];grind)
    (by unfold plus;rw [j,k,d₀]) (s+w) (by grind)
  unfold mirror plus at z
  rw [j,k,e,show c+(s+w)=a+w by grind,show c-(s+w)=t-w by grind] at z
  grind
#print axioms reflection
end Reflect
