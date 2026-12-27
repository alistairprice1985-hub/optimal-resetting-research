import ArborForward
import ArborFlux
import ArborPhysical
import WitnessResolvent
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
namespace Arbor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

open Witness DiskProof
variable {W : Tree R} {P : Bridge.Table R}

def isolated (ρ : R → R) : Tree R :=
  ⟨fun _ => 1,fun _ => 1,fun _ => 1,ρ⟩

theorem networkArm (p : Density e ρ) (h : 0<e) :
    Network 0 0 0 e (isolated ρ) := by
  have t : Density 0 (fun _ : R => (1:R)) := ⟨regularC 1,fun _ _ => le_refl _⟩
  exact ⟨⟨le_refl _,le_refl _,le_refl _,le_of_lt h⟩,t,t,t,p⟩

theorem Family.limb (p : Family 0 b d e W) (hs : 0<s) (N : Nat) :
    Limb e s W.side (fun i => (p.P s i).side) (fun i => (p.Q s i).side) N := by
  have t := p.series s hs
  refine ⟨by rw [t.seed]; rfl,fun i _ => (t.eqn i).side,
    fun i _ => ?_,fun i _ => (t.eqn i).reflecting.2⟩
  change 0≤(p.P s (i+1)).side 0
  rw [(t.eqn i).zero]; exact le_refl _

theorem Family.load (p : Family 0 b d e W) (hc : CompleteUnit R) (hs : 0<s)
    {m : Matrix R} (h : Basis e s W.side m) : s*p.armJet 0 s=Arbor.load m := by
  have j := p.series _ hs
  have q := (j.eqn 0).side
  rw [j.seed] at q
  have u := h.neumann (Hom.hit q hc) hc
    (by unfold slope; rw [(j.eqn 0).reflecting.2]; grind)
  unfold hit slope at u
  rw [(j.eqn 0).zero] at u
  unfold armJet Arbor.load
  grind

theorem scaledPw (_hk : 1≤K) (i : Nat) (s X : R) (P : Bridge.Table R) :
    pw X s (i+1)*normalized K P i s=pw X (K⁻¹*s) (i+1)*P i (K⁻¹*s) := by
  unfold pw normalized resize
  rw [show 2*(K⁻¹*s)=K⁻¹*(2*s) by grind,Moments.pow_mul_base K⁻¹ (2*s),Semiring.pow_succ K⁻¹ i]
  grind

theorem Family.directProbe (p : Family c b d e W) (hc : CompleteUnit R) (hs : 0<s)
    (hk : 1≤K) (j : b+c=1) (h : Peak d (K⁻¹*s) W.back X) (N : Nat) :
    Probe (normalized K p.moment) N s (1+X) := by
  have t := mul_pos (inverseScale hk).1 hs
  obtain ⟨a,l⟩ := (p.series _ t).current N
  apply probeQuadrature hs (show 0<1+X by have := h.inside.1; grind)
  rw [←show pw (1+X) s (N+1)=(1+X)*(2*s)^(N+1) from rfl,scaledPw hk]
  exact a.mainPeak hc t j l h N (le_refl _)

def SideValue (e K : R) (ρ : R → R) (P : Bridge.Table R) :=
  ∀ s, 0<s → ∃ m, Basis e (K⁻¹*s) ρ m ∧ s*P 0 s=Arbor.load m

theorem sideProbe [Bridge.Euclidean R] (hc : CompleteUnit R) (hs : 0<s) (hk : 1≤K)
    (p : Density e ρ) (h : Peak e (K⁻¹*s) ρ X)
    (v : SideValue e K ρ P) (q : Moments.Ladder P N) :
    Probe P N s X := by
  have y := lt_of_lt_of_le h.inside.1 h.inside.2
  obtain ⟨a⟩ := (networkArm p y).family hc
  have z := (inverseScale hk).1
  have t := mul_pos z hs
  have j := a.armLadder hc y p N
  have r : ∀ s, 0<s → P 0 s=normalized K a.armJet 0 s := by
    intro x hx
    obtain ⟨m,b,u⟩ := v x hx
    have w := a.load hc (mul_pos z hx) b
    unfold normalized resize
    rw [Semiring.pow_zero]
    have := congrArg (fun y => x⁻¹*y) (u.trans w.symm)
    have := Field.inv_mul_cancel (show x≠0 by grind)
    grind
  apply probeQuadrature hs h.inside.1
  rw [q.unique (normalizeLadder hk j) r N (le_refl _) s hs,
    ←show pw X s (N+1)=X*(2*s)^(N+1) from rfl,scaledPw hk]
  exact (a.limb t N).admittance hc t
    (fun i _ => ((a.series _ t).eqn i).zero) h N (le_refl _)

#print axioms sideProbe

end Arbor
