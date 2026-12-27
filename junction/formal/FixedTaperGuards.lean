import FixedTaperLens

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

variable {ε₀ : R} {G₀ : Join.Grid E₀ n (t*α) d s L ε}
variable (F₁ : EndArm G₀ κ₁ X B K e₀ mode) (F₂ : EndArm G₀ κ₂ Y B K e₀ mode)

theorem guardPair (hp : Deck (2*n) (64*(t*α)) p)
    (o : Axis d y x) (hr : 0≤r) (eq : B*r=x^2-1) (l : x≤L) (active : 1≤e₀*x) :
    (x-1)*(1+(1+y)*read p (2*n) y)-2*ε*(x-1)≤F₁.Y p r ∧
    x-1-2*ε*(x-1)≤F₂.Y (fun _ => 0) r := by
  have q₀:=Deck.null (n:=2*n) (show 0≤64*(t*α) by have :=G₀.zp;grind)
  have o₀:=le_of_lt o.range
  have e : r*B=x^2-1 := by grind
  refine ⟨F₁.high p hp x y r o₀ active l hr e o.project,?_⟩
  have k:=F₂.high _ q₀ x y r o₀ active l hr e o.project
  rw [zeroMask] at k
  grind

variable (u₀ : Setup rev n a g e₀ H s₀ D d₀ t h B₀ d s B L b)
include u₀

theorem Setup.clamp (path : Path b c J₀ Jc C₀ S₀ X₀ Y₀)
    (m : FieldData (band d₀ n) δ n P S₁ V A₀ b α h)
    (tab : Chart rev b c a g d t (band d₀ n) C₀ S₀ Y₀ P S₁ V A₀)
    (w : Window (band d₀ n) δ n D d t h)
    (f : Supply n s₀ d₀ t α ε₀ e) (fee : 2*ε≤ε₀)
    (q : Deck (2*n) (64*(t*α)) p) (v : band d₀ n y) :
    -e≤adjustment rev b c a g d t n C₀ S₀ Y₀ F₁.Y (F₂.Y (fun _=>0)) p y := by
  have o:=insideAxis u₀.dp (u₀.bandIn v)
  have eq:=o.eq u₀.energy
  have k:=(mul_le_mul_iff_of_pos_left u₀.dp).mp
    (le_trans (o.bandIff.mp (u₀.bandIn v)) u₀.cutoff)
  have r:=w.nn v
  obtain ⟨_,_,s₁,v₁,a₁⟩:=pathEst path u₀.bp r
  obtain ⟨h₁,h₂,_⟩:=ordered rev s₁ v₁ u₀.aBounds.1 (le_of_lt u₀.gp)
  obtain ⟨l,r'⟩:=guardPair F₁ F₂ q o r eq k (le_of_lt (u₀.left v o))
  have p₀ : 0<α := by have :=m.pos;grind
  have h₀:=readBound u₀.growth p₀ m.cross.cap q v.1 v.2.1
  have c₀:=u₀.growth.spend
  unfold charge at c₀
  have g₀:=u₀.growth.window w.radius w.small
  have h₃:=mul_le_mul_of_nonneg_left (g₀.skewCap v).2.2.1 (le_of_lt f.ep)
  unfold plusY at h₃
  have :=f.tiny
  have :=f.width
  have :=G₀.ep
  have :=f.ep
  exact residualBound o.range (lt_of_lt_of_le zero_lt_one h₁) h₂ (by grind (ematch := 0))
    (tab y v).1 (by grind (ematch := 0)) (by grind (ematch := 0))
    (by grind (ematch := 0)) (by grind (ematch := 0)) l r' v.1 (by grind (ematch := 0))

end Optical.Taper.Fixed
