import CondenseCloud
import CondenseFold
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
/-- Clear one arm, make the sampled residues on the second arm have a
common sign, and absorb the regular parts into a single bounded map. -/
theorem condense (hc : CompleteUnit R) (hs : 0≤s) (hk : 0<K) (hp : 0<δ)
    (u : Backdrop.Pool μ ω s K U) (v : Backdrop.Pool ν ψ s K V)
    (sm : ∀ i,i<n → μ i≤400*δ) (lg : ∀ i,n≤i → 400*δ<μ i)
    (p₀ : Sky δ P₀) (s₀ : Sky δ S₀) (v₀ : Sky δ V₀) (w₀ : Sky δ W₀)
    (pp : 0<(P₀ (real (32*δ))).re) (sp : 0<(S₀ (real (32*δ))).re)
    (vp : 0<(V₀ (real (32*δ))).re) (wp : 0≤(W₀ (real (32*δ))).re)
    (f : Formula K m U V P₀ S₀ V₀ W₀) :
    ∃ d : Nat, d≤11*n+72 ∧ Sheet (Witness.segment K m) δ
      (2^(100*n+723)*m 0 (K⁻¹*(32*δ))) d := by
  obtain ⟨G,gg,gb,gi,ge⟩ := u.clearArm hs hk hp sm lg
  have pos : ∀ i,i<n → 0<μ i := fun i _ => u.pos i
  obtain ⟨Q,qg,qb,qe⟩ := clearProduct hp pos
  let X := K⁻¹*(U (K⁻¹*(32*δ))).v
  have h : 0<32*δ := by grind
  have nn : 0≤X := poleNN u hs h
  have c : Cloud δ (10*n+4) G X := ⟨gg,gb⟩
  have a := nodeCloud p₀ s₀ pp sp qg qb c nn
  have b := branchCloud hp v₀ w₀ vp wp qg qb c nn
  have r (x : R) (l : 0≤x) (t : x≤64*δ) :
      (branch Q V₀ W₀ G (real (-x))).im=0 :=
    branchNeg v₀ w₀ (by rw [qe];rfl) (gi x l t)
  have i := branchReal v₀ w₀ (qe _) (ge _ h)
  have an : 0≤(P₀ (real (32*δ))).re+(S₀ (real (32*δ))).re*X := by
    have := mul_nonneg (le_of_lt sp) nn;grind
  have bp : 0<(V₀ (real (32*δ))).re+32*δ*(W₀ (real (32*δ))).re*X := by
    have := mul_nonneg (mul_nonneg (le_of_lt h) wp) nn;grind
  have q := mul_le_mul_of_nonneg_right (productFloor hp pos (by grind : δ≤32*δ)) (le_of_lt bp)
  rw [Semiring.one_mul] at q
  obtain ⟨d,t,p⟩ := foldPoles (F:=Witness.segment K m) hc hs hk hp v pos a b r i an bp q
    (fun x l => axisIdentity v₀ w₀ f (qe x) (ge x l) l)
  refine ⟨d,by omega,?_⟩
  rw [show 100*n+723=10*(10*n+72)+3 by omega,f _ h]
  exact p
#print axioms condense
end Prism.Horizon
