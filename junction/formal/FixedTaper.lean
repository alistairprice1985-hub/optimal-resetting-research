import FixedTaperTotal

/-! A common optical grid for both orientations of an unequal pair and
for the long-arm regime. Only one arm needs a variable polynomial.
The supplied node list may have arbitrary close contacts in the
interpolation band. -/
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

variable {ε₀ : R}

theorem reserve (t₀ : Growth n H s₀ D d₀ t h B₀)
    (f : Supply n s₀ d₀ t α ε₀ e) (qp : 0<q) :
    ∃ ε,0<ε ∧ 2*ε≤ε₀ ∧ ε*2^(120*n)≤1 ∧ q*ε≤1 := by
  let ε := (2+q)⁻¹*ε₀
  have k : 0<2+q := by grind
  have i : 0<ε := mul_pos (inv_pos_iff.mpr k) f.eps
  have j : (2+q)*ε=ε₀ := by
    unfold ε;rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by grind),Semiring.one_mul]
  have a := mul_pos qp i
  have d : ε≤ε₀ := by grind
  have s :=t₀.spend
  unfold charge at s
  have := f.tiny
  exact ⟨ε,i,by grind,le_trans (mul_le_mul_of_nonneg_right d
    (le_of_lt (GrowthPower.two _))) f.lens,by grind⟩

theorem prepare (hc : CompleteUnit R) (exp : Switch.BM.Exponential E₀)
    (u : Setup rev n a g e₀ H s₀ D d₀ t h B₀ d s B L b)
    (path : Path b c J₀ Jc C₀ S₀ X₀ Y₀) (unit : ∀ x, Inside 1 x → J₀.w x=1)
    (id : Matches b c C₀ S₀ Y₀ P₀ T₀ V₀ W₀)
    (nodes : Nodes (band d n) δ τ n) (twice : Contact.Pairs τ n)
    (qp : 0<q) (qg : 1≤2*g*q) :
    ∃ z ε, ∃ G₀ : Join.Grid E₀ n z d s L ε, ε*2^(120*n)≤1 ∧ q*ε≤1 ∧
      ∀ {mode : Boundary.Design R} {κ₁ κ₂ X Y K : R},
        ∀ (A₁ : ShortArm G₀ κ₁ X B K e₀ mode) (A₂ : LongArm G₀ κ₂ Y B K e₀ q mode),
          ∃ p, Deck (2*n) (64*z) p ∧ ∀ M₀,
            Receipt rev b c a g B C₀ S₀ Y₀ (A₁.Y p) (A₂.Y (fun _ => 0)) M₀ →
            ∀ r, 0≤r → Floor (b*a*g) B M₀ r (Marks d t n τ r) := by
  obtain ⟨P,f,V,z,α,m,chart⟩ := u.chart hc path unit nodes.left nodes.small
  have w := u.shrink nodes.left nodes.small
  have z₀ := u.growth
  have a₀ : 0<α := by have :=m.pos;grind
  have t₀ := mul_pos z₀.tp a₀
  obtain ⟨ε₀,e,supply⟩ := z₀.supply m.pos m.cross.cap
  obtain ⟨ε,j,fee,h₁,h₂⟩ := reserve z₀ supply qp
  obtain ⟨G₀⟩:=Join.grid hc exp (show 0<n by have :=z₀.dim;omega)
    t₀ u.dp w.tiny u.sp u.large j supply.power
  refine ⟨_,_,G₀,h₁,h₂,?_⟩
  intro mode κ₁ κ₂ X Y K A₁ A₂
  let F₁ := A₁.toEndArm
  let F₂ := A₂.toEndArm
  have sm : SmallMap (band d₀ n) δ n (t*α) e
      (adjustment rev b c a g d t n C₀ S₀ Y₀ F₁.Y (F₂.Y (fun _ => 0))) :=
    ⟨supply.small,u.continuous F₁ _ _ _ _ _,
      fun _ r => u.patchBook F₁ F₂ hc path (fun x k => by rw [unit x k];exact le_refl _) id
        supply (Contact.nodeInner nodes z₀.dim) r,
      fun _ r _ v _ => u.clamp F₁ F₂ path m chart w supply fee r v⟩
  obtain ⟨p,k,o⟩:=u.plateau hc path m chart nodes twice sm
  refine ⟨p,k,?_⟩
  intro M₀ z
  exact u.allRates A₁ A₂ hc path k a₀ m.cross.cap (le_trans fee supply.tiny)
    qg nodes z (o M₀ z)

#print axioms prepare
end Optical.Taper.Fixed
