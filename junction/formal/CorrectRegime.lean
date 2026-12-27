import CorrectFamily
import CorrectCompact
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
/-- No convergence assumption on either contact rate, the prefactor, or
the short-arm excess. Δ is the limit of the scaled length correction. -/
structure Regime (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] where
  f : Nat → Sample R
  Δi : Nat → R
  Δ : R
  D : R
  d : R
  B : R
  α : R
  w : R
  q : R
  C : R
  L : R
  eLim : Lim (fun i => (f i).e) 0
  excess : ∀ i, 8*(f i).H ≤ 3*Δi i
  lim : Lim Δi Δ
  dLim : Lim (fun i => (f i).D) D
  gain : Lim (fun i => (f i).d) d
  bLim : Lim (fun i => (f i).B) B
  aLim : Lim (fun i => (f i).exp.α) α
  wLim : Lim (fun i => (f i).exp.w) w
  qLim : Lim (fun i => (f i).exp.q) q
  cLim : Lim (fun i => (f i).C) C
  lLim : Lim (fun i => (f i).exp.C) L
  bp : 0 < B
  dp : 0 < D
  gainPos : 0 < d
  gp : 0 < q+w-α^2

namespace Regime
variable (r : Regime R)
def g := r.q+r.w-r.α^2

theorem sub (hc : CompleteUnit R) :
    ∃ (a : Family R) (σ : Nat → Nat), Cofinal σ ∧ (∀ i, a.f i=r.f (σ i)) ∧
      a.B=r.B ∧ a.D=r.D ∧ a.g=r.g ∧ 8*a.H≤3*r.Δ := by
  have ep (i : Nat) := (r.f i).ep
  have hpos (i : Nat) := le_of_lt (r.f i).hp
  have Δp := r.lim.nn (fun i => by have := r.excess i; have := hpos i; grind)
  have t := r.lim.up (show r.Δ<r.Δ+1 by grind)
  obtain ⟨H,j,k,h⟩ := compact (f:=fun i => (r.f i).H) hc ep r.eLim hpos
    (show 0<r.Δ+1 by grind) (t.imp (fun i a => by have := r.excess i; have := hpos i; grind))
  have e := ((Lim.const 8).mul h).le ((Lim.const 3).mul (r.lim.pick k))
    (Late.all (fun i => r.excess (j i)))
  obtain ⟨B,b,o⟩ := limitBound (r.gain.pick k) r.gainPos ((r.cLim.pick k).sq.mul h)
  obtain ⟨v,l,u,p⟩ := compact (f:=fun i => (r.f (j i)).v) hc (fun i => ep (j i))
    (r.eLim.pick k) (fun i => le_of_lt (r.f _).vp) b (o.imp (by
      intro i q
      have y := (r.f (j i)).localization hc
      apply (mul_le_mul_iff_of_pos_left (r.f (j i)).growth.dp).mp
      have := y.2
      grind))
  obtain ⟨M,m,x⟩ := limitBound (Lim.const (1:R)) zero_lt_one ((r.cLim.pick k).mul h)
  obtain ⟨z,n,a,w⟩ := compact (f:=fun i => (r.f (j (l i))).z) hc (fun i => ep (j (l i)))
    (r.eLim.pick (k.comp u)) (fun i => le_of_lt (r.f _).zp) m ((x.pick u).imp (by
      intro i q
      have y := (r.f (j (l i))).localization hc
      have := y.1
      grind))
  let σ := fun i => j (l (n i))
  have s : Cofinal σ := k.comp (u.comp a)
  exact ⟨⟨fun i => r.f (σ i),H,r.D,z,v,r.B,r.α,r.w,r.q,r.C,r.L,
    r.eLim.pick s,h.pick (u.comp a),r.dLim.pick s,w,p.pick a,r.bLim.pick s,r.aLim.pick s,
    r.wLim.pick s,r.qLim.pick s,r.cLim.pick s,r.lLim.pick s,r.bp,r.dp,r.gp⟩,
    σ,s,fun _ => rfl,rfl,rfl,rfl,e⟩

theorem lower (hc : CompleteUnit R) :
    ∃ H, 0 ≤ H ∧ 8*H ≤ 3*r.Δ ∧ 16*r.D^2*r.g ≤ r.B*H^4 ∧
      (Late (fun i => (r.f i).Zero) → 64*r.D^2*r.g ≤ 3*r.B*H^4) := by
  obtain ⟨a,σ,s,e,b,d,g,h⟩ := r.sub hc
  have p := (a.positive hc).2.2
  rw [b,d,g] at p
  refine ⟨a.H,a.hLim.nn (fun i => le_of_lt (a.f i).hp),h,p,?_⟩
  intro z
  have t := a.endpoint hc ((z.pick s).imp (fun i q => by rw [e]; exact q))
  rw [b,d,g] at t
  exact t
#print axioms lower
end Regime
end Correct
