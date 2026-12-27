import ContrastAnchor
import ContrastPath
import ContrastHigh
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace Contrast
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}
open YLow Short.RI Short.Vol Prism.JunctionLink
variable {w₀ w₁ w₂:R → R} {hc:CompleteUnit R} {M₀: R → Jet R}

open Correct
variable {P₁ T₁ V₁ W₁ X₁ Y₁:R → Jet R}
variable {N₁ S₁ O₁ H₁:R → R → R} {Q₁:R → Jet R}
variable {κ:Kernel (1:R)} {τ:Kernel c}

variable {g₀:Arbor.Medium w₀ w₁ w₂ b c x y K}

theorem smallUp (hc:CompleteUnit R) (g:Arbor.Medium w₀ w₁ w₂ b c x y K)
    (o:Ident m (g.meanTable hc 0)) (h:K≤2) (e:30000≤x ∨ 30000≤y)
    (l:0≤r) (a:10000000000*r≤1) (k:m 1 r=0) : 0<m 2 r := by
  obtain ⟨hb,hl,unit,l₁,l₂⟩ := g.lengths
  obtain ⟨s,h₁,h₂⟩ := g.floor
  obtain ⟨X,i⟩ := loaded hc l₁ h₁ g.ceiling.2.1
  obtain ⟨Y,j⟩ := loaded hc l₂ h₂ g.ceiling.2.2
  obtain ⟨C,S,A,B,P,T,V,W,p,z⟩ := regPath hc s hb hl unit
  have q := matchJet hc o p z i j rfl rfl l
  have t := pathLow hc p z (fun x u=>le_trans (g.ceiling.1 x u) h) l (by grind)
  have b₀ : Regime 128 r c := ⟨by grind,l,by grind,le_of_lt hl,by grind⟩
  have u := YLow.low b₀ t (i.low h r l) (j.low h r l) (q.1.symm.trans k)
  rw [q.2]
  rcases e with d|d
  · have := i.big r l a d;have := u.1;grind
  have := j.big r l a d
  apply Classical.byContradiction
  intro v
  have e : (Y r).v<40*128 := (u.2.2.2.2 (by unfold profile at v;grind)).1
  grind

theorem promote (g:Arbor.Medium w₀ w₁ w₂ b c x y K) (h:K≤H) :
    Arbor.Medium w₀ w₁ w₂ b c x y H :=
  ⟨g.floor,⟨fun t i=>le_trans (g.ceiling.1 t i) h,fun t i=>le_trans (g.ceiling.2.1 t i) h,
    fun t i=>le_trans (g.ceiling.2.2 t i) h⟩,g.lengths⟩

theorem Ident.raise (o:Ident m (g₀.meanTable hc 0)) (h:K≤H) :
    Ident m ((promote g₀ h).meanTable hc 0) := by
  refine ⟨o.1,?_⟩
  intro r p
  have y := canonical hc (promote g₀ h)
  rw [o.2 r p,←y.positive _ p]
  exact (y.spatial _ (le_of_lt p) _).mp ((g₀.solved hc).1.expected r p)

theorem outside (hc:CompleteUnit R) (v:High hc) :
    ∃ L H:R,0<L ∧ 1<H ∧ ∀ {b c x y K:R} {w₀ w₁ w₂:R → R}
      (g:Arbor.Medium w₀ w₁ w₂ b c x y K) {m:Nat → R → R},
      Ident m (g.meanTable hc 0) → K≤2 → K≤H → (L≤x ∨ L≤y) →
      ∀ r,0≤r → m 1 r=0 → 0<m 2 r := by
  let d := (10000000000:R)⁻¹
  have w : 0<d := inv_pos_iff.mpr (by grind)
  obtain ⟨L,H,p,q,s⟩ := v d w
  refine ⟨L+30000,H,by grind,q,?_⟩
  intro b c x y K w₀ w₁ w₂ g m o h i a r l k
  by_cases t:10000000000*r≤1
  · exact smallUp hc g o h (by grind) l t k
  have z : d≤r := by
    apply (mul_le_mul_iff_of_pos_left (show (0:R)<10000000000 by grind)).mp
    unfold d;rw [Field.mul_inv_cancel (by grind)];grind
  obtain ⟨F,u⟩ := physical hc (promote g i)
  have t₀ := (o.raise i).jet u.curve u.table l
  rw [t₀.2.2]
  exact s _ u (by grind) r z (upperRate hc g o _ l k) (t₀.2.1.symm.trans k)

#print axioms smallUp
end Contrast
