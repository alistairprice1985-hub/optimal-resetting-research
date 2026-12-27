import StoppedImpulse
import StoppedExcursion
import StoppedDecay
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

variable {N : Ultra R}


structure Witness (c b d e r : R) (W A U : Arbor.Tree R) : Prop where
  arg : RegTree c b d e A
  img : RegTree c b d e U
  patch : Approach c b d e U
  base : ∀ s,∃ H, Equation c b d e s W (mix (-1) (feed s r (center A)) U) (center A) H

def Frame.row (D₀ : Frame c b d e r W) (A : Arbor.Tree R) (h : R) (n : Nat) :=
  D₀.panel A h n-(A.trunk 0)*D₀.panel (unit R) h n
noncomputable def Frame.mean (D₀ : Frame c b d e r W) (N : Ultra R) (A : Arbor.Tree R) (t : R) :=
  D₀.avg N A t-(A.trunk 0)*D₀.avg N (unit R) t

theorem Witness.control (p : Witness c b d e r W A U) (D₀ : Frame c b d e r W) (N : Ultra R)
    (x : R) (i : 0<x) :
    ∃ C B L,N.ev (fun h => Control (D₀.row A h) (D₀.panel U h)
      (D₀.panel (unit R) h) h x C B L) := by
  obtain ⟨B,a,l⟩:=boundedTree p.img
  obtain ⟨C,m,k⟩:=D₀.motion p.img p.patch l i
  have n:=le_of_lt a
  refine ⟨C,B,2*r*B,D₀.event N ?_⟩
  intro h v
  have g:=D₀.walk _ (unitReg _ _ _ _) h v
  have q:=D₀.walk _ p.img h v
  have u:=(D₀.walk _ p.arg h v).mixIn g v.hc (-(A.trunk 0))
  refine ⟨v.pos,m,n,mul_nonneg (mul_nonneg (by grind) v.charge) n,
    g.down v (D₀.start _ _),k h v,?_⟩
  intro j
  obtain ⟨H,w⟩:=p.base h⁻¹
  have t:=u.rate q v n (by rw [D₀.start];exact l) (H:=H) (by
    rw [D₀.start,D₀.start,D₀.start];exact w) j
  unfold Frame.row Frame.panel site
  dsimp only [site,mix,pair] at t
  grind (ematch := 0)

theorem Witness.dynkin (p : Witness c b d e r W A U) (D₀ : Frame c b d e r W) (N : Ultra R)
    (i : 0≤t) : Integral (D₀.avg N U) t (D₀.mean N A t-D₀.mean N A 0) :=
  propagate D₀.comp (p.control D₀ N) (D₀.live N)
    (fun x l => (D₀.trace N p.arg x l).sub
      ((Lim.const N _).mul (D₀.trace N (unitReg _ _ _ _) x l)))
    (D₀.trace N p.img) (D₀.trace N (unitReg _ _ _ _)) i
#print axioms Witness.dynkin

end Stopped
