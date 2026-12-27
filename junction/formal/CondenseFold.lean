import CondenseSigns
import CondenseJoin
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Bridge
namespace Prism.Horizon
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {μ ω ν ψ β : Nat → R} {s K M δ x y a b X Y : R} {U V : R → YLow.Jet R}
  {A B D G Q P₀ S₀ V₀ W₀ : Map R} {n i j N k : Nat} {m F : Table R} {u z : C R}
open Backdrop
/-- Choose sign-correcting factors, then remove the poles of the second arm. -/
theorem foldPoles (hc : CompleteUnit R) (hs : 0≤s) (hk : 0<K) (hp : 0<δ)
    (v : Pool ν ψ s K V) (u : ∀ i,i<n → 0<μ i)
    (p : Cloud δ N A a) (t : Cloud δ N B b)
    (r : ∀ x,0≤x → x≤64*δ → (B (real (-x))).im=0)
    (l : B (real (32*δ))=real y) (an : 0≤a) (bp : 0<b) (by' : b≤y)
    (eq : ∀ x,0<x → Tower.product μ δ n x*F 0 x=
      (A (real x)).re+(B (real x)).re*(K⁻¹*(V (K⁻¹*x)).v)) :
    ∃ d : Nat, d≤n+N ∧ Sheet F δ (2^(10*N+3)*(a+b*(K⁻¹*(V (K⁻¹*(32*δ))).v))) d := by
  obtain ⟨k,sm,lg⟩ := v.sift (64*δ)
  obtain ⟨j,β,hj,g,sg⟩ := findRoots hc hp v t r l bp by' sm
  obtain ⟨Q,qg,qb,qe⟩ := clearProduct hp g
  have c := (p.scale qg qb).relax (show 9*j+N≤10*N by omega) an
  have e := (t.scale qg qb).relax (show 9*j+N≤10*N by omega) (le_of_lt bp)
  have ax (i : Nat) (h : i<k) : (Q (real (-(ν i)))*B (real (-(ν i)))).im=0 := by
    rw [qe,mulIm,r _ (le_of_lt (v.pos i)) (sm i h),realIm]
    grind
  obtain ⟨D,dg,db,de⟩ := v.remainder hs hk hp sm lg e.germ e.size ax
  refine ⟨n+j,by omega,⟨Bridge.join n μ β,ν,_,k,(fun z => Q z*A z+D z),
    joinSize u g,v.pos,alikePoles v hs qe sg,?_,?_,?_⟩⟩
  · intro z h i
    exact (c.germ z (by grind) i).add (dg z h i)
  · intro z h
    exact foldedSize (c.size z (by grind)) (db z h) an
  intro x xp w
  have m := de x xp w
  dsimp only at m ⊢
  rw [qe] at m
  rw [joinValue,qe]
  exact align (eq x xp) m
#print axioms foldPoles
end Prism.Horizon
