import Mathlib.Data.Real.Archimedean
import Realize
import SwitchSharp
import SwitchBMStrict

namespace RealRestart.Switches
open Switch Switch.Design Switch.Design.Path
open Degree FirstStep Transient FiniteChain EventPaid
set_option maxHeartbeats 2000000

theorem eventSwitches (xs : List Nat)
    (A : Matrix ℝ) (u : Nat → ℝ) (nd : xs.Nodup)
    (off : Off xs A) (row : Row xs A) (esc : Escapes xs A)
    (pn : ∀ i∈xs, 0≤u i) (mass : total xs u=1) :
    ∃ (M : ℝ → ℝ → ℝ) (cs : List ℝ),
      cs.length≤(xs.length-1)/2 ∧ (∀ c∈cs, 0<c) ∧ Realizes M cs ∧
      ∀ r, 0≤r →
        (∃ S : ℝ → ℝ, Survival S ∧ ∃ w j b, Clocks S xs A r w j b) ∧
        (∀ c : ℝ, 0≤c → ∃ D : EventPaid.Charge ℝ, D.cost=c) ∧
        ∀ (S : ℝ → ℝ) (w j b : Nat → ℝ), Survival S → Clocks S xs A r w j b →
          ∀ D : EventPaid.Charge ℝ,
            Converges (fun n => avg xs u (elapsed xs w j b (kernel A u 0) u D n))
              (M D.cost r) :=
  Switch.eventSwitches (xs:=xs) complete A u nd off row esc pn mass

#print axioms eventSwitches

theorem sharp (cs : List ℝ)
    (pos : ∀ c∈cs, 0<c) (ne : 0<cs.length) (z : Bool) :
    let N := 2*cs.length+1+z.toNat
    (∀ (F : Matrix ℝ) is p, Example cs z F is p → N ≤ is.length) ∧
    (∃ (F : Matrix ℝ) (p : Nat → ℝ), (Path.ks N).length=N ∧
       Example cs z F (Path.ks N) p ∧ Path.ReversiblePath N F ∧ ∀ i, i<N → 0<p i) ∧
    (∃ (F : Matrix ℝ) (is : List Nat), is.length=N ∧ 0∈is ∧
       Example cs z F is (point ℝ · 0) ∧ ∀ i∈is, 0<act is F (fun _ => 1) i) :=
  Switch.Design.sharp complete cs pos ne z

#print axioms sharp

theorem inversePath (z : Bool) (cs : List ℝ)
    (pos : ∀ c∈cs, 0<c) :
    let N := 2*cs.length+1+z.toNat
    ∃ (F : Matrix ℝ) (p : Nat → ℝ),
      (ks N).length=N ∧ (ks N).Nodup ∧ ReversiblePath N F ∧
      (∀ i, i<N → 0<p i) ∧ normalized (fun i _ => p i) (ks N) ∧
      Physical (Transient.fixed F) (ks N) (fun i _ => p i) 0 ∧
      Wins (withDelay (Transient.fixed F) (ks N) (fun i _ => p i) 0) z cs :=
  Switch.Design.Path.inversePath complete z cs pos

#print axioms inversePath

theorem pathEvents (z : Bool) (cs : List ℝ)
    (pos : ∀ c∈cs, 0<c) :
    let N := 2*cs.length+1+z.toNat
    ∃ (F : Matrix ℝ) (p : Nat → ℝ) (M : ℝ → ℝ → ℝ),
      (ks N).length=N ∧ (ks N).Nodup ∧ ReversiblePath N F ∧
      (∀ i, i<N → 0<p i) ∧ normalized (fun i _ => p i) (ks N) ∧
      Physical (Transient.fixed F) (ks N) (fun i _ => p i) 0 ∧ Wins M z cs ∧
      ∀ r, 0≤r →
        (∃ S : ℝ → ℝ, Survival S ∧ ∃ w j b, Clocks S (ks N) F r w j b) ∧
        (∀ c : ℝ, 0≤c → ∃ D : EventPaid.Charge ℝ, D.cost=c) ∧
        ∀ (S : ℝ → ℝ) (w j b : Nat → ℝ), Survival S → Clocks S (ks N) F r w j b →
          ∀ D : EventPaid.Charge ℝ,
            Converges (fun n => avg (ks N) p (elapsed (ks N) w j b (kernel F p 0) p D n))
              (M D.cost r) :=
  Switch.Design.Path.pathEvents complete z cs pos

#print axioms pathEvents

theorem inverseFinite (z : Bool) (cs : List ℝ)
    (pos : ∀ c∈cs, 0<c) :
    ∃ (F : Matrix ℝ) (ks : List Nat),
      ks.length=2*cs.length+1+z.toNat ∧ ks.Nodup ∧ 0∈ks ∧
      normalized (point ℝ) ks ∧
      FiniteChain.Physical (Transient.fixed F) ks (point ℝ) 0 ∧
      (∀ i∈ks, 0 < act ks F (fun _ => 1) i) ∧
      Wins (FiniteChain.withDelay (Transient.fixed F) ks (point ℝ) 0) z cs :=
  Switch.Design.inverseFinite complete z cs pos

#print axioms inverseFinite

theorem designedEvents (z : Bool) (cs : List ℝ)
    (pos : ∀ c∈cs, 0<c) :
    ∃ (F : Matrix ℝ) (ks : List Nat) (M : ℝ → ℝ → ℝ),
      ks.length=2*cs.length+1+z.toNat ∧ ks.Nodup ∧ 0∈ks ∧
      normalized (point ℝ) ks ∧
      Physical (Transient.fixed F) ks (point ℝ) 0 ∧
      (∀ i∈ks, 0 < act ks F (fun _ => 1) i) ∧ Wins M z cs ∧
      ∀ r, 0≤r →
        (∃ S : ℝ → ℝ, Survival S ∧ ∃ w j b, Clocks S ks F r w j b) ∧
        (∀ c : ℝ, 0≤c → ∃ D : EventPaid.Charge ℝ, D.cost=c) ∧
        ∀ (S : ℝ → ℝ) (w j b : Nat → ℝ), Survival S → Clocks S ks F r w j b →
          ∀ D : EventPaid.Charge ℝ,
            Converges (fun n => avg ks (point ℝ · 0)
              (elapsed ks w j b (kernel F (point ℝ · 0) 0) (point ℝ · 0) D n))
              (M D.cost r) :=
  Switch.Design.designedEvents complete z cs pos

#print axioms designedEvents

end RealRestart.Switches

namespace RealRestart.Switches.Brownian
open Switch
set_option maxHeartbeats 2000000

/-- Real exponential as constructed from completeness, with ODE uniqueness below. -/
noncomputable def exp : ℝ → ℝ := Classical.choose (BM.existsExp complete)

theorem exponential : BM.Exponential exp := Classical.choose_spec (BM.existsExp complete)

theorem ode : exp 0=1 ∧ Critical.Diff exp exp ∧
    ∀ E : ℝ → ℝ, E 0=1 → Critical.Diff E E → E=exp :=
  ⟨exponential.zero,exponential.diff,fun _ z d => BM.odeUnique complete exponential z d⟩

theorem finite (μ : List (ℝ × ℝ)) (m : BM.Law μ) :
    ∃ cs, cs.length≤μ.length-1 ∧ (∀ c∈cs, 0<c) ∧
      Realizes (BM.loss exp μ) cs ∧ BM.RateList exp μ cs := by
  obtain ⟨cs,k,p,h⟩ := BM.finite complete exponential m
  exact ⟨cs,k,p,h,BM.rates exponential m h⟩

theorem sharp (cs : List ℝ) (p : ∀ c∈cs,0<c) :
    (∀ μ, BM.Law μ → Realizes (BM.loss exp μ) cs → cs.length+1≤μ.length) ∧
    (∃ μ : List (ℝ × ℝ), BM.Law μ ∧ μ.length=cs.length+1 ∧
      Realizes (BM.loss exp μ) cs ∧ BM.RateList exp μ cs) :=
  BM.sharp complete exponential cs p

#print axioms ode
#print axioms finite
#print axioms sharp
end RealRestart.Switches.Brownian

namespace RealRestart.Switches.Brownian
open Switch

theorem exactSize (cs : List ℝ) (p : ∀ c∈cs,0<c) :
    (∀ μ, BM.Law μ → BM.RateList exp μ cs → cs.length+1≤μ.length) ∧
    (∃ μ : List (ℝ × ℝ), BM.Law μ ∧ μ.length=cs.length+1 ∧ BM.RateList exp μ cs) :=
  BM.exactSize complete exponential cs p

theorem paidOptimal (μ : List (ℝ × ℝ)) (m : BM.Law μ) (c r : ℝ) (cp : 0<c) :
    BM.WinsAt exp μ c r ↔ 0<r ∧ ∀ y,0<y →
      BM.charged complete exp μ c r≤BM.charged complete exp μ c y :=
  BM.paidOptimal complete exponential m cp

#print axioms exactSize
#print axioms paidOptimal
end RealRestart.Switches.Brownian

namespace RealRestart.Switches.Brownian
open Switch

theorem nondegenerate {μ : List (ℝ × ℝ)} {cs : List ℝ} {c r : ℝ}
    (m : BM.Law μ) (p : ∀ a∈cs,0<a) (w : BM.RateList exp μ cs)
    (k : μ.length=cs.length+1) (cp : 0<c) (opt : BM.WinsAt exp μ c r) :
    let s := BM.sqrtRate complete r
    0<BM.der (BM.der (BM.deficit exp μ c s)) s :=
  BM.strictRate complete exponential m p w k cp opt

#print axioms nondegenerate
end RealRestart.Switches.Brownian
