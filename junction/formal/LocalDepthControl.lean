import LocalDepth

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

theorem prepareUpperDepth (hc : CompleteUnit R) (exp : Switch.BM.Exponential E₀)
    (u : Setup false n a g e₀ H s₀ D d₀ t h B₀ d s B L b)
    (path : Path b c J₀ Jc C₀ S₀ X₀ Y₀) (unit : ∀ x, Inside 1 x → J₀.w x=1)
    (id : Matches b c C₀ S₀ Y₀ P₀ T₀ V₀ W₀)
    (nodes : Nodes (band d n) δ τ n) (twice : Contact.Pairs τ n)
    {qs : List R} (pairs : PairedList (rate t d) qs τ) (len : n=2*qs.length) :
    ∃ z ε, ∃ G₀ : Join.Grid E₀ n z d s L ε, ε*2^(120*n)≤1 ∧
      ∀ {mode : Boundary.Design R} {κ₁ κ₂ X Y K : R},
        ∀ (A₁ : ShortArm G₀ κ₁ X B K e₀ mode) (A₂ : ShortArm G₀ κ₂ Y B K e₀ mode),
          ∃ p, Deck (2*n) (64*z) p ∧ ∀ M₀ : R → R,
            (∀ r,0≤r → b*a*g*r*M₀ r=b*a*g*(C₀ r 1-1)+
              poly (a*S₀ r 1) (g*vertical b c C₀ Y₀ r)
                (joint b c S₀ Y₀ r) (A₁.Y p r) (A₂.Y (fun _ => 0) r)) →
            (∀ r,rate t d (-δ)<r → r<rate t d δ →
              Floor (b*a*g) B M₀ r (Marks d t n τ r)) ∧
            Depth.Control (b*a*g) B t (rate t d (-δ)) (rate t d δ) qs M₀ ∧
            (∀ r x,0<r → 1≤x → 1≤e₀*x → B*r=x^2-1 → B≤b*a*g*M₀ r) := by
  obtain ⟨P,f,V,z,α,m,chart⟩ := u.chart hc path unit nodes.left nodes.small
  have w := u.shrink nodes.left nodes.small
  have z₀ := u.growth
  have a₀ : 0<α := by have :=m.pos;grind
  have t₀ := mul_pos z₀.tp a₀
  obtain ⟨ε₀,e,supply⟩ := z₀.supply m.pos m.cross.cap
  obtain ⟨ε,j,fee,h₁,_⟩ := reserve z₀ supply (show (0:R)<1 from zero_lt_one)
  obtain ⟨G₀⟩:=Join.grid hc exp (show 0<n by have :=z₀.dim;omega)
    t₀ u.dp w.tiny u.sp u.large j supply.power
  refine ⟨_,_,G₀,h₁,?_⟩
  intro mode κ₁ κ₂ X Y K A₁ A₂
  have sm : SmallMap (band d₀ n) δ n (t*α) e
      (adjustment false b c a g d t n C₀ S₀ Y₀ A₁.Y (A₂.Y (fun _ => 0))) :=
    ⟨supply.small,u.continuous A₁.toEndArm _ _ _ _ _,
      fun _ r => u.patchBook A₁.toEndArm A₂.toEndArm hc path (fun x k => by rw [unit x k];exact le_refl _) id
        supply (Contact.nodeInner nodes z₀.dim) r,
      fun _ r _ v _ => u.clamp A₁.toEndArm A₂.toEndArm path m chart w supply fee r v⟩
  obtain ⟨p,k,o⟩:=u.plateauDepth hc path m chart nodes twice sm
  refine ⟨p,k,?_⟩
  intro M₀ z
  refine ⟨?_,?_,?_⟩
  · intro r lo hi
    have pos : 0<δ := by
      by_cases y : δ=0
      · rw [y,show -(0:R)=0 by grind] at lo
        rw [y] at hi
        have :=lt_trans lo hi
        grind (ematch := 0)
      have :=nodes.left
      grind
    have i : 1≤(n:R) := by
      have :=z₀.dim
      rw [show n=n-1+1 by omega,Semiring.natCast_succ]
      have :=cast_nn (R:=R) (n-1);grind
    obtain ⟨y,_,p₀,rfl⟩:=inBand hc i (le_of_lt u.dp) u.tiny z₀.tp pos nodes.small lo hi
    have p₁ : patch y := by
      have :=Contact.nodeInner nodes z₀.dim
      unfold patch;grind
    have k₀:=(o M₀ z y (z₀.patch p₁)).1
    refine ⟨k₀.1,?_,?_⟩
    · intro eq
      obtain ⟨j,l,h⟩:=k₀.2.mp eq
      exact ⟨j,l,by rw [h]⟩
    rintro ⟨j,l,h⟩
    rw [h]
    exact (o M₀ z _ ((u.nodes nodes).inside _ l).1).1.2.mpr ⟨j,l,rfl⟩
  · intro r lo hi
    have pos : 0<δ := by
      by_cases y : δ=0
      · rw [y,show -(0:R)=0 by grind] at lo
        rw [y] at hi
        have :=lt_trans lo hi
        grind
      have :=nodes.left
      grind
    have i : 1≤(n:R) := by have :=z₀.big;grind
    obtain ⟨y,_,p₀,rfl⟩:=inBand hc i (le_of_lt u.dp) u.tiny z₀.tp pos nodes.small lo hi
    have step : patch y := by
      have :=Contact.nodeInner nodes z₀.dim
      unfold patch;grind
    exact Depth.value z₀.tp (lt_of_lt_of_le zero_lt_one u.base) step pairs nodes len z₀.big
      ((o M₀ z y (z₀.patch step)).2 step)
  intro r x hr xr edge eq
  exact u.rateUpper A₁ A₂ path k a₀ m.cross.cap (le_trans fee supply.tiny)
    z (fun y v => (o M₀ z y v).1.1) hr xr edge eq

#print axioms prepareUpperDepth
end Optical.Taper.Fixed

