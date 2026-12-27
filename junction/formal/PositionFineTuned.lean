import PositionFineSelect
import PositionFineSigns
import PositionFineSample

/-! The calibrated windows control the full mean. Above and below
the retained band the strict inequalities from the fixed grid apply. -/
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

namespace Precise
variable {κ ℓ T Δ : R} {G₀ : Join.Grid E₀ n z d s L ε}

open Fine Prism.JunctionLink Arbor
variable {G : Join.Grid E₀ n (t*α) d s L ε}

theorem complete (hc : CompleteUnit R) (o : Setup rev n a g e₀ H s₀ D d₀ t h B₀ d s B L b)
    (F₁ : ShortArm G κ₁ X B K e₀ mode) (F₂ : LongArm G κ₂ Y B K e₀ q mode)
    (path : Path b c J₀ Jc C₀ S₀ X₀ Y₀) (hp : Deck (2*n) (64*(t*α)) p)
    (i : 0<α) (j : α≤2) (fee : 2*ε≤t) (qg : 1≤2*g*q)
    (z₀ : Receipt rev b c a g B C₀ S₀ Y₀ (F₁.Y p) (F₂.Y (fun _ => 0)) M₀)
    (main : ∀ y,band d₀ n y → B≤b*a*g*M₀ (rate t d y)) :
    ∀ r,0≤r → B≤b*a*g*M₀ r := by
  intro r hr
  by_cases f : r=0
  · rw [f];exact le_of_lt z₀.origin
  have k : 0<r:=by grind
  have p₀:=lt_of_lt_of_le zero_lt_one o.base
  obtain ⟨x,y,ax,eq,a₀⟩:=everyRate hc o.dp p₀ k o.energy
  by_cases m : L<x
  · exact le_of_lt (o.largeRate path z₀ k
      (tailLarge o.mult p₀ k eq o.large o.limit m))
  by_cases low : e₀*x≤1
  · exact le_of_lt (o.lowRate F₁ F₂ path hp qg z₀ k ax.range eq low)
  by_cases h : 10000*(n:R)<d*x
  · exact le_of_lt (o.highRate F₁.toEndArm F₂.toEndArm path hp i j fee z₀ ax
      k eq (by grind) (by grind) h)
  rw [a₀]
  exact main y (o.bandOut ax (by grind) (by grind))

theorem tuneFrame (hc : CompleteUnit R) (cp : 0<c) (unit : b+c=1) (kp : 1≤K)
    (o : Setup rev n a g e₀ H s₀ D d₀ t h B₀ d s B L b)
    (path : Path b c (kernel hc (uniform R))
      (kernel hc (regSuffix (uniform R) (le_of_lt o.bp) unit)) C₀ S₀ X₀ Y₀)
    (id : Matches b c C₀ S₀ Y₀ P₀ T₀ V₀ W₀)
    (A : ShortArm G κ₁ (first rev L₁ L₂) B K e₀ mode)
    (T : LongArm G κ₂ (last rev L₁ L₂) B K e₀ q mode)
    (j₁ : Forward A.toEndArm) (j₂ : Forward T.toEndArm)
    (qp : 0<q) (qg : 1≤2*g*q)
    (usr : first rev b (b*c)*g*κ₁=1) (vsr : last rev b (b*c)*a*κ₂=1)
    (m : FieldData (band d₀ n) δ n P S₁ V A₀ b α h)
    (tab : Chart rev b c a g d t (band d₀ n) C₀ S₀ Y₀ P S₁ V A₀)
    (w : Window (band d₀ n) δ n D d t h)
    (f : Supply n s₀ d₀ t α ε₀ e) (fee : 2*ε≤ε₀)
    (u : Budget n k σ) (nodes : Centres n k σ τ) (h₀ : Rows τ k n F₀)
    (base₀ : Base (band d₀ n) n (t*α) (ideal d b t P S₁ V A₀) p) :
    Visible mode hc b c L₁ L₂ K k (1+σ^13) := by
  let U:=shift p (t*α) σ F₀ k
  have ap:0<α:=by have :=m.pos;grind
  have z:=mul_pos o.growth.tp ap
  have q₁ (θ) (v : Box k θ) : Deck (2*n) (64*(t*α)) (U θ) :=
    h₀.shifted u v base₀.good z
  obtain ⟨W,hw⟩:=Precise.samples hc o.bp cp unit kp path id A T
    o.sizeData.1 o.gp (lt_of_lt_of_le zero_lt_one o.base) qp qg usr vsr q₁
  have signs (θ) (j : Box k θ) := Precise.margins o A.toEndArm T.toEndArm
    j₁ j₂ path m tab w f fee u nodes h₀ base₀ j (hw θ j).1
  have ct (r) (hr : 0<r) := Precise.familyScalar (U:=U) A.toEndArm
    (fun i _ =>shiftCont _ _ _ _ _ _) q₁ (fun θ j =>(hw θ j).1) hr
  obtain ⟨θ,vθ,p₀⟩:=settle hc (scale o) u nodes (V₁:=W) (b:=b*a*g)
    (fun θ j => (hw θ j).2.2.1) ct (fun θ j => (hw θ j).2.2.2) signs
  obtain ⟨receipt,⟨ℓ,r,v,m₀,md,res⟩,_⟩:=hw θ vθ
  have low:=complete hc o A T path (q₁ _ vθ) ap m.cross.cap (le_trans fee f.tiny)
    qg receipt (fun _ hy => internalCover u nodes (scale o) (signs _ vθ) p₀ hy)
  have hits:=select u nodes (scale o) o.mult (signs _ vθ) p₀ low
  refine ⟨ℓ,r,v,m₀,md,carry hits ?_⟩
  intro r hr
  exact ((canonical hc md).spatial r hr _).mp ((res.spatial r hr _).mpr rfl)

#print axioms tuneFrame

end Precise
end Optical.Taper.Fixed

