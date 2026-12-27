import HorizonScale
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

open Witness (Abs)
open Backdrop (chunk single)
namespace Horizon
variable {M δ : R} {d N i j : Nat} {β μ ω τ : Nat → R} {F H J : Table R}

variable [Euclidean R] {g : Map R}

/-- Partial fractions of one sign plus a bounded holomorphic background.
    Only the latter needs a Cauchy estimate, uniformly on the real interval. -/
structure Sheet (F : Table R) (δ M : R) (d : Nat) : Prop where
  clear : ∃ (β μ ω : Nat → R) (n : Nat) (g : Map R),
    (∀ i,i<d → 0<β i) ∧ (∀ i,0<μ i) ∧ Alike ω n ∧
    (∀ z,mag z≤48*δ → ∀ j,Germ j g z) ∧ (∀ z,mag z≤48*δ → mag (g z)≤M) ∧
    ∀ x,0<x → x<48*δ → Tower.product β δ d x*F 0 x=(g (real x)).re+chunk μ ω n 0 x

theorem Sheet.bound (a : Sheet F δ M d) (hc : CompleteUnit R) (hp : 0<δ)
    (h : Ladder F (k+1)) (ok : 0≤M) (dk : d<k)
    (r : Roots (Stationary F) k δ τ) (hs : δ≤s) (small : s≤9*δ) :
    2^k*δ^2*(F 1 s)^2≤16*M^2 := by
  obtain ⟨β,μ,ω,n,g,b,p,l,j,y,v⟩ := a.clear
  obtain ⟨H,hh,eq⟩ := polynomial β δ d h
  have c := Witness.diffLadder hh (Backdrop.chunkLadder (ω:=ω) p n (k+1))
  have rem (x : R) (hx : 0<x) (w : x≤9*δ) : Abs (H k x-chunk μ ω n k x) (M*((18*δ)⁻¹)^k) := by
    apply Witness.cauchyBox (m:=fun i x => H i x-chunk μ ω n i x) hc hp c _ j y hx w
    intro t u e
    dsimp only
    rw [eq,v t u e]
    grind
  obtain ⟨x,u,w,z,q⟩ := Tower.estimate (F:=F) (H:=H) hc hp b dk
    (fun i hi => h i (by omega)) (fun i hi => hh i (by omega)) (fun t _ => eq t) r
  have f : Abs (chunk μ ω n k x) (M*((18*δ)⁻¹)^k) := by
    have := rem x u (by grind)
    unfold Abs at *; grind
  have e : Abs (Tower.product β δ d s*F 1 s) ((k:R)*(2*(M*((18*δ)⁻¹)^k))*s^(k-1)) := by
    apply q s _ hs (by have := f.nn; grind)
    intro t a h
    have b1 := chunkMono p l u a f
    have := (rem t (by grind) (by grind)).add b1
    unfold Abs at *; grind
  exact size hp hs small (by omega) ok (e.relax (productFloor hp b hs))

#print axioms Sheet.bound

end Horizon
end Prism
