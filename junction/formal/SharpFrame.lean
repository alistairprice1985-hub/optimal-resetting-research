import SharpTaper
import SharpAssigned
import FixedFactory
import FixedEndMain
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

theorem contactsFromFrame (hc : CompleteUnit R) (exp : Switch.BM.Exponential E₀)
    (ends : EndProduction R)
    (kp : 1≤K) (cp : 0<c) (unit : b+c=1)
    (fr : Frame E₀ rev n b c L₁ L₂ K) (dim : n=2*m) (pos : 1≤m) :
    ∃ x y Z B t, 0<x ∧ x<y ∧ 0<Z ∧ 0<B ∧ 0<t ∧ 2≤10^44*(n:R)^3*(y-x) ∧
      ∀ qs : List R,qs.length=m → (∀ r∈qs,x<r ∧ r<y) →
        ∀ mode : Boundary.Design R, Assigned mode hc b c L₁ L₂ K Z B t x y qs := by
  obtain ⟨a,g,e₀,H,s₀,D,d₀,t,h,B₀,d,s,B,L,κ₁,κ₂,q,o,qo,qg,u,v,km,kn,
    fl,core,room,away,hs,hl⟩:=fr.data
  have bp:=o.bp
  obtain ⟨ap,bb,dp,ds,_⟩:=o.sizeData
  have zp:=mul_pos (mul_pos bp ap) o.gp
  have qp:0<q:=by grind
  have dn:=o.growth.big
  have lo:1≤(n:R):=by grind
  obtain ⟨δ,l,hash⟩:=nodeRadius lo
  have rad : 4*δ*(n:R)≤1:=by rw [hash]; exact le_refl _
  have w:=placeWidth o.growth.tp lo l hash d
  obtain ⟨px,xy₁,xy₂⟩:=bandInterval lo (le_of_lt dp) ds o.growth.tp l rad
  refine ⟨_,_,b*a*g,B,t,px,lt_trans xy₁ xy₂,zp,bb,o.growth.tp,?_,?_⟩
  · have :=mul_le_mul_of_nonneg_left w
      (mul_nonneg (show (0:R)≤10^44 by grind) (sq_nonneg (a:=(n:R))))
    have :=o.growth.price
    grind (ematch := 0)
  intro qs len pts mode
  obtain ⟨τ,nodes,pair,twice,eq⟩:=placeAt hc (le_of_lt dp) ds o.growth.tp dim pos l rad len pts
  obtain ⟨C,S,X,Y,P₀,T₀,V₀,W₀,path,id⟩:=regPath hc (uniform R) (le_of_lt bp) cp unit
  obtain ⟨z,ε,G,tiny,_,finish⟩:=prepareSharp hc exp o path (fun _ _ => rfl) id nodes twice qp qg
  obtain ⟨A⟩:=(ends hc (o.terminal G km room core fl tiny) mode).1 hs
  obtain ⟨T⟩:=(ends hc (o.terminal G kn away core fl tiny) mode).2 q qo hl
  obtain ⟨p,deck,ok⟩:=finish A T
  have j:=sharpPlant hc bp cp unit path id A T ap o.gp bb qp qg u v deck ok
  have i : ∃ x,x∈qs := by
    cases qs with
    | nil => simp at len;omega
    | cons x l => exact ⟨x,by simp⟩
  exact j.assign hc kp bp cp zp unit i (fun x u => le_of_lt (lt_trans px (pts x u).1)) eq
    o.growth.tp dp bb ds dn (by omega) l nodes pair


#print axioms contactsFromFrame

end Optical.Taper.Fixed
