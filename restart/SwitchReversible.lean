import SwitchPath
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.Design
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b x y c e : R} {n k d : Nat}
open FirstStep
variable {X Y : Nat → R} {is : List Nat} {i : Nat} {r s h m : R}
variable {B D τ H : R} {S T : R → Prop} {z : Bool}
variable {j : Site R} {xs ys us : List (Site R)}
variable {V : (Nat → R) → R → R → R} {A E : R → R}

open Transient Degree
variable {u : R}

namespace Path
variable {t K L δ : R} {as bs : List R}

variable {F G J U W : FieldFn R}

variable {κ : R} {p q : Nat → R}

variable {w : Law R} {f : (Nat → R) → R → R}


open EventPaid FiniteChain

theorem inversePath (hc : CompleteUnit R) (z : Bool) (cs : List R)
    (pos : ∀ c∈cs, 0<c) :
    let N := 2*cs.length+1+z.toNat
    ∃ (F : Matrix R) (p : Nat → R),
      (ks N).length=N ∧ (ks N).Nodup ∧ ReversiblePath N F ∧
      (∀ i, i<N → 0<p i) ∧ normalized (fun i _ => p i) (ks N) ∧
      Physical (Transient.fixed F) (ks N) (fun i _ => p i) 0 ∧
      Wins (withDelay (Transient.fixed F) (ks N) (fun i _ => p i) 0) z cs := by
  obtain ⟨ds,perm,ord⟩ := sortCosts cs
  obtain ⟨B,b,bound⟩ := finiteCap ds
  obtain ⟨xs,τ,e,t,sm,plan⟩ := grid z b (fun c l => pos _ (perm.mem_iff.mp l)) ord
  obtain ⟨as,t,p,n,u,v,w⟩ := prescribe hc b (by rw [e]; exact bound) plan (z:=z) rfl t sm
  have q : (costs xs).Perm cs := by rw [e]; exact perm
  rw [q.length_eq] at n
  dsimp only
  rw [←n]
  exact ⟨generator as t,p,length _,distinct _,detailed u,v.1,v.norm,scaledPhysical u v,w.perm q⟩

theorem pathEvents (hc : CompleteUnit R) (z : Bool) (cs : List R)
    (pos : ∀ c∈cs, 0<c) :
    let N := 2*cs.length+1+z.toNat
    ∃ (F : Matrix R) (p : Nat → R) (M : R → R → R),
      (ks N).length=N ∧ (ks N).Nodup ∧ ReversiblePath N F ∧
      (∀ i, i<N → 0<p i) ∧ normalized (fun i _ => p i) (ks N) ∧
      Physical (Transient.fixed F) (ks N) (fun i _ => p i) 0 ∧ Wins M z cs ∧
      ∀ r, 0≤r →
        (∃ S : R → R, Survival S ∧ ∃ w j b, Clocks S (ks N) F r w j b) ∧
        (∀ c : R, 0≤c → ∃ D : EventPaid.Charge R, D.cost=c) ∧
        ∀ (S : R → R) (w j b : Nat → R), Survival S → Clocks S (ks N) F r w j b →
          ∀ D : EventPaid.Charge R,
            Converges (fun n => avg (ks N) p (elapsed (ks N) w j b (kernel F p 0) p D n))
              (M D.cost r) := by
  obtain ⟨F,p,l,d,v,m,n,ok,w⟩ := inversePath hc z cs pos
  refine ⟨F,p,withDelay (Transient.fixed F) _ (fun i _ => p i) 0,l,d,v,m,n,ok,w,?_⟩
  intro r rp
  refine ⟨clocksExist hc ok.escape rp,fun c cp => ⟨constant c cp,constantCost c cp⟩,?_⟩
  intro S w j b s cl D
  exact (fromClocks hc s d n ok rp cl D).2

#print axioms inversePath
#print axioms pathEvents
end Path
end Switch.Design
