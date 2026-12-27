import FixedLocalStart
import LocalDepthZero
import LocalDepthControl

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

variable {w₀ w₁ w₂ H₁ H₂ : R → R} {σ : Density 1 w₀}
variable {L₁ L₂ K₀ κ η : R}
variable {G₀ : Join.Grid E₀ n z d s L ε}
open Prism.JunctionLink Arbor

theorem zeroIntervalDepth (hc : CompleteUnit R) (exp : Switch.BM.Exponential E₀)
    (kp : 1≤K) (cp : 0<c) (unit : b+c=1)
    (low : 10^96*X < (b*c)^4) (large : 1≤K*X)
    (fr : LocalFrame E₀ n b c X X K X) (dim : n=2*m) (pos : 1≤m) :
    ∃ x y Z B t, 0<x ∧ x<y ∧ 0<Z ∧ Z≤1 ∧ 0<B ∧ 0<t ∧
      B*X^2=64*10^96*(n:R)^4 ∧ 2≤10^44*(n:R)^3*(y-x) ∧
      ∀ qs : List R,qs.length=m → (∀ r∈qs,x<r ∧ r<y) →
        K*(b*c)^2≤10^42*B → ∀ mode : Boundary.Design R, DeepZero mode hc b c X K Z B t x y qs := by
  obtain ⟨a,g,e₀,H,s₀,D,d₀,t,h,B₀,d,s,B,L,κ₁,κ₂,o,u,v,km,kn,
    fl,core,room,away,hs,hl,cost,eq,scale⟩:=fr.data
  have bp:=o.bp
  obtain ⟨ap,bb,dp,ds,_⟩:=o.sizeData
  have zp:=mul_pos (mul_pos bp ap) o.gp
  have zq:b*a*g≤1:=by
    have i:=o.sum
    have j:=mul_le_mul_of_nonneg_left (show a≤2 by grind) (le_of_lt (mul_pos bp o.gp))
    have k:=congrArg (fun x:R=>b*x) eq
    grind
  have two:=o.growth.big
  have one:1≤(n:R):=by grind
  obtain ⟨δ,hd,ht⟩:=nodeRadius one
  have l : 4*δ*(n:R)≤1:=by rw [ht];exact le_refl _
  have w:=placeWidth o.growth.tp one hd ht d
  obtain ⟨px,p₀,p₁⟩:=bandInterval one (le_of_lt dp) ds o.growth.tp hd l
  refine ⟨_,_,_,B,t,px,lt_trans p₀ p₁,zp,zq,bb,o.growth.tp,cost,?_,?_⟩
  · have :=mul_le_mul_of_nonneg_left w
      (mul_nonneg (show (0:R)≤10^44 by grind) (sq_nonneg (a:=(n:R))))
    have :=o.growth.price
    grind (ematch := 0)
  intro qs len pts price mode
  obtain ⟨τ,nodes,pairs,twice,e⟩:=placeAt hc (le_of_lt dp) ds o.growth.tp dim pos hd l len pts
  obtain ⟨C,S,X₀,Y,P₀,T₀,V₀,W₀,path,id⟩:=regPath hc (uniform R) (le_of_lt bp) cp unit
  obtain ⟨z,ε,G,tiny,finish⟩:=prepareUpperDepth hc exp o path (fun _ _ => rfl) id nodes twice pairs (by omega)
  obtain ⟨A⟩:=(endProduction R hc (o.terminal G km room (Or.inl core) fl tiny) mode).1 hs
  obtain ⟨D⟩:=(endProduction R hc (o.terminal G kn away (Or.inl core) fl tiny) mode).1 hl
  obtain ⟨p,deck,ok⟩:=finish A D
  have q₀:=Deck.null (n:=2*n) (show 0≤64*z by have:=G.zp;grind)
  obtain ⟨M,means,m⟩:=regionRead hc bp cp unit path id A.toEndArm D.toEndArm deck q₀ u v
  exact zeroRegionDepth hc kp bp cp unit px A D deck q₀ low large price bb km kn zp zq scale
    (ok M m).2.2 means (ok M m).1 e (ok M m).2.1

#print axioms zeroIntervalDepth

/-- For distinct prescribed rates, each contact has positive second derivative. -/
theorem DeepZero.regular {hc : CompleteUnit R} {qs : List R}
    (p : DeepZero mode hc b c X K Z B t x y qs)
    (zp : 0<Z) (bp : 0<B) (tp : 0<t) (xp : 0<x)
    (nd : qs.Nodup) (pts : ∀r∈qs,x<r ∧ r<y) :
    ∃ w v : R → R, mode.accepts w ∧ mode.accepts v ∧
      ∃ g : Medium flat w v b c X X K,
        (∀ r,0<r → physicalMean g hc 0 < physicalMean g hc r) ∧
        (∀ r,x<r → r<y → Floor Z B (physicalMean g hc) r (r∈qs)) ∧
        Depth.Nondegenerate (physicalMean g hc) qs ∧
        Depth.Control Z B t x y qs (physicalMean g hc) := by
  obtain ⟨w,v,i,j,g,zero,h,ctrl⟩:=p
  obtain ⟨F,u,eq⟩:=(canonical hc g).smooth
  refine ⟨w,v,i,j,g,zero,h,⟨F,u,eq,?_⟩,ctrl⟩
  intro a l
  obtain ⟨lo,hi⟩:=pts _ l
  exact Depth.curv hc zp bp tp xp lo hi nd l ((h a lo hi).2.mpr l)
    ctrl u.diff u.twice eq

#print axioms DeepZero.regular


end Optical.Taper.Fixed

