import PositionFineTuned

/-! Fine barriers at a prescribed junction. The two interiors have a
common optical frequency, but may have different physical speeds, lengths,
and terminal masses. There is no lower bound on the first path length b
beyond the hypotheses on the supplied frame. -/
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper.Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B D E H K L M X Y Z δ α β γ ε : R}
variable {d₀ s₀ B₀ e₀ κ₁ κ₂ q g : R}
variable {j i n m k N : Nat} {f F V A₀ P S₁ S₂ E₀ : R → R} {S : R → Prop}
variable {p l τ : Nat → R} {rev : Bool}
open Short.Vol Short.RI Short.Taylor YLow
variable {C₀ S₀ X₀ Y₀ : R → R → R}
variable {M₀ A₂ : R → R} {A₁ : (Nat → R) → R → R}
variable {J₀ : Kernel (1:R)} {Jc : Kernel c}
variable {mode : Boundary.Design R}
variable {P₀ T₀ V₀ W₀ : R → Jet R}

open Brouwer (Scalar Box)
variable {θ : Nat → R} {F₀ : Nat → Nat → R}
variable {σ L₁ L₂ ε₀ : R}

/-- The fine separated-minimum construction for either orientation of
a fixed frame. Both reflecting segments have exactly the specified lengths. -/
theorem frameVisible (hc : CompleteUnit R) (exp : Switch.BM.Exponential E₀)
    (cp : 0<c) (unit : b+c=1) (kp : 1≤K)
    (fr : Frame E₀ rev n b c L₁ L₂ K)
    (u : Fine.Budget n k σ) (nodes : Fine.Centres n k σ τ)
    (even : ∃ m,n=2*m) (mode : Boundary.Design R) :
    Fine.Visible mode hc b c L₁ L₂ K k (1+σ^13) := by
  obtain ⟨a,g,e₀,H,s₀,D,d₀,t,h,B₀,d,s,B,L,κ₁,κ₂,q,o,qo,qg,usr,vsr,km,kn,
    fl,core,room,away,hs,hl⟩:=fr.data
  have qp : 0<q:=lt_of_lt_of_le zero_lt_one qo
  obtain ⟨C,S,X,Y,P₀,T₀,V₀,W₀,path,id⟩:=regPath hc (uniform R) (le_of_lt o.bp) cp unit
  have w:=o.shrink (δ:=0) (le_refl _) (by grind)
  obtain ⟨P,S₁,V,A₀,α,m,tab⟩:=o.chart hc path (fun _ _ => rfl) w.radius w.small
  have ap : 0<α:=by have :=m.pos;grind
  have z:=mul_pos o.growth.tp ap
  obtain ⟨ε₀,e,f⟩:=o.growth.supply m.pos m.cross.cap
  obtain ⟨ε,ep,fee,tiny,_⟩:=reserve o.growth f qp
  obtain ⟨G⟩:=Join.grid hc exp (show 0<n by have :=o.growth.dim;omega) z o.dp
    w.tiny o.sp o.large ep f.power
  obtain ⟨A,j₁⟩:=(Precise.mount hc (o.terminal G km room core fl tiny) mode).1 hs
  obtain ⟨T,j₂⟩:=(Precise.mount hc (o.terminal G kn away core fl tiny) mode).2 q qo hl
  obtain ⟨F,h₀⟩:=Fine.rows u.positive nodes.arc
  obtain ⟨p,base₀⟩:=Fine.makeBase w m (o.growth.patch (by
    unfold patch;rw [normPos (le_refl _)];grind)) o.growth.dim even
  exact Precise.tuneFrame hc cp unit kp o path id A T j₁ j₂ qp qg usr vsr m tab w
    f fee u nodes h₀ base₀

#print axioms frameVisible
end Optical.Taper.Fixed

