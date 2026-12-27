import SemigroupIncrements

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Stopped
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e r s t u v x y z h l B C D X Y K L M α β γ δ ε η τ : R} {i j k n m : Nat}
variable {f g F G S : R → R}
open Short.Vol Short.RI Arbor
variable {W U V H J T Z A A₀ A₁ X₀ X₁ : Arbor.Tree R}
variable {P Q : Nat → Arbor.Tree R}
variable {ρ : R → R} {N : Ultra R}
variable {D₀ : Frame c b d e r W}

variable {S₁ S₂:R → Arbor.Tree R → Arbor.Tree R} {o:Spot c b d e}

open Classical in
/-- Evaluation at the initial site at time zero. At positive times
    only the surviving mass contributes. -/
noncomputable def point (T:R → Arbor.Tree R → Arbor.Tree R)
    (o:Spot c b d e) (V:Arbor.Tree R) (t:R) : R :=
  if 0<t then o.get (T t V) else o.get V

theorem pointZero (S₁:R → Arbor.Tree R → Arbor.Tree R) (o:Spot c b d e) (V:Arbor.Tree R) :
    point S₁ o V 0=o.get V := by rw [point,if_neg (by grind)]

theorem pointPos (S₁:R → Arbor.Tree R → Arbor.Tree R) (o:Spot c b d e)
    (V:Arbor.Tree R) (a : 0<t) : point S₁ o V t=o.get (S₁ t V) := by rw [point,if_pos a]

namespace Frame
variable (D₀ : Frame c b d e r W) (N:Ultra R) (o:Spot c b d e)
def panelAt (U:Arbor.Tree R) (h:R) (i:Nat) := o.get (D₀.seq U h i)

theorem traceAt (q : RegTree c b d e U) :
    Trace N (D₀.panelAt o U) (point (D₀.flow N) o U) := by
  intro t a
  rw [point]
  split
  next => exact D₀.flowLim N _ q o
  next k =>
    rw [show t=0 by grind]
    intro ε i
    apply D₀.event
    intro h v
    dsimp only [panelAt]
    rw [tickZero D₀.comp v.pos,D₀.start]
    unfold DiskProof.Close;grind

theorem liveAt : Decay (point (D₀.flow N) o (unit R)) := by
  have g := D₀.traceAt N o (unitReg c b d e)
  constructor
  · intro x y a t
    have i:=le_trans a t
    apply (g _ i).le (g _ a)
    apply D₀.event
    intro h q
    exact (D₀.walk _ (unitReg _ _ _ _) h q).downAt q (D₀.start _ _) o _ _
      ((tickAt D₀.comp q.pos a).mono (tickAt D₀.comp q.pos i) q.pos t)
  intro x a
  have k h (q : Clock d r h) := (D₀.walk _ (unitReg _ _ _ _) h q).unitControl
    q (D₀.start _ _) (tick h x) o
  exact ⟨(Lim.const N 0).le (g _ a) (D₀.event N (fun _ q => (k _ q).1)),
    (g _ a).le (Lim.const N 1) (D₀.event N (fun _ q => (k _ q).2.1))⟩

theorem controlAt (a : Acts c b d e r W U V) (p : RegTree c b d e V)
    (y : C₀ c b d e (center V)) (i:0<x) :
    ∃ C B A, N.ev (fun h => Control (D₀.panelAt o U h) (D₀.panelAt o V h)
      (D₀.panelAt o (unit R) h) h x C B A) := by
  obtain ⟨B,w,l⟩ := boundedTree p
  obtain ⟨δ,z,f⟩ := splitTol i (show (0:R)<2 by grind)
  obtain ⟨T,H,J,m,t⟩ := y.strong D₀.comp D₀.net.lengths δ z
  obtain ⟨C,j,u⟩ := m.steps D₀
  have n:=le_of_lt w
  refine ⟨C,B,2*r*B,D₀.event N ?_⟩
  intro h v
  have g:=D₀.walk _ (unitReg _ _ _ _) h v
  have q:=D₀.walk _ p h v
  have b₀:=D₀.walk _ (a.strong.reg D₀.comp) h v
  refine ⟨v.pos,le_of_lt j,n,mul_nonneg (mul_nonneg (by grind) v.charge) n,
    g.downAt v (D₀.start _ _) o,?_,?_⟩
  · rw [←f]
    exact swingAt q g (D₀.walk _ (m.reg D₀.comp).1 h v) v (D₀.start _ _)
      (l.t 0 ⟨le_refl _,D₀.net.lengths.1⟩) (le_of_lt z) (u h v)
      (by rw [D₀.start,D₀.start,D₀.start];exact t) o
  exact b₀.rateAt q v n (by rw [D₀.start];exact l) (by rw [D₀.start,D₀.start];exact a) o

theorem dynkinAt (a : Acts c b d e r W U V) (p : RegTree c b d e V)
    (y : C₀ c b d e (center V)) (i:0≤t) :
    Integral (point (D₀.flow N) o V) t (point (D₀.flow N) o U t-o.get U) := by
  have t₁ := propagate D₀.comp (fun _ => D₀.controlAt N o a p y) (D₀.liveAt N o)
    (D₀.traceAt N o (a.strong.reg D₀.comp)) (D₀.traceAt N o p) (D₀.traceAt N o (unitReg _ _ _ _)) i
  rw [pointZero] at t₁
  exact t₁
end Frame

#print axioms Frame.dynkinAt

end Stopped

