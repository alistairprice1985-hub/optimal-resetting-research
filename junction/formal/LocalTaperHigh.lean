import LocalTaper
import RegSign

/-! The local equal-level interpolation and the upper part of the
rate axis use only the physical transfer identity. At the common
edge e₀*x=1 use both short-arm lower bounds. No condition on the
mass or the value of the mean at zero is imposed. -/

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

theorem commonEdge (ep : 0<e) (ee : 2*e≤1) (eq : e*x=1) (hr : 0<x^2-1)
    (l : 0≤s) (k : 0≤v) (j : 1≤A)
    (i : 8*e*(x^2-1)≤u) (h : 8*e*(x^2-1)≤w) :
    x^2-1≤poly s v A u w := by
  have q : 0≤8*e*(x^2-1) := le_of_lt (mul_pos (by grind) hr)
  have z:=mulWeak q q i h
  have b:=mul_le_mul_of_nonneg_right j
    (mul_nonneg (le_trans q i) (le_trans q h))
  have c:=mul_nonneg l (le_trans q i)
  have d:=mul_nonneg k (le_trans q h)
  have r : 1≤64*e^2*(x^2-1) := by
    have w:=mul_le_mul_of_nonneg_left ee (le_of_lt ep)
    have m:=congrArg (fun y => y*y) eq
    dsimp only at m
    grind
  have a:=mul_le_mul_of_nonneg_right r (le_of_lt hr)
  unfold poly;grind

variable {G₀ : Join.Grid E₀ n (t*α) d s L ε}
theorem loadSign (F₁ : EndArm G₀ κ₁ X B K e₀ mode)
    (hp : Deck (2*n) (64*(t*α)) p) (h : 0≤r) : 0≤F₁.Y p r := by
  rw [F₁.Yeq hp]
  exact mul_nonneg h (le_of_lt (mul_pos (inv_pos_iff.mpr F₁.kp)
    ((F₁.solver p hp).rhoPositive h)))

section
variable (F₁ : ShortArm G₀ κ₁ X B K e₀ mode) (F₂ : ShortArm G₀ κ₂ Y B K e₀ mode)
variable (u₀ : Setup false n a g e₀ H s₀ D d₀ t h B₀ d s B L b)
include u₀

theorem Setup.rateUpper (path : Path b c J₀ Jc C₀ S₀ X₀ Y₀)
    (hp : Deck (2*n) (64*(t*α)) p)
    (i : 0<α) (j : α≤2) (fee : 2*ε≤t)
    (z : ∀ r,0≤r → b*a*g*r*M₀ r=b*a*g*(C₀ r 1-1)+
        poly (a*S₀ r 1) (g*vertical b c C₀ Y₀ r)
          (joint b c S₀ Y₀ r) (F₁.Y p r) (F₂.Y (fun _ => 0) r))
    (main : ∀ y,band d₀ n y → B≤b*a*g*M₀ (rate t d y))
    (hr : 0<r) (xr : 1≤x) (edge : 1≤e₀*x) (eq : B*r=x^2-1) :
    B≤b*a*g*M₀ r := by
  have p₀:=lt_of_lt_of_le zero_lt_one u₀.base
  have hr₀:=le_of_lt hr
  have h : 0<x^2-1 := by rw [←eq]; exact mul_pos p₀ hr
  have v : 1<x := by
    by_cases i : x=1
    · rw [i] at h;grind
    grind
  have q₀:=Deck.null (n:=2*n) (show 0≤64*(t*α) by have :=G₀.zp;grind)
  obtain ⟨h₀,z₀,s₁,s₂,w₀⟩:=pathEst path u₀.bp hr₀
  obtain ⟨f,_,g₀,g₂⟩:=ordered false s₁ s₂ u₀.aBounds.1 (le_of_lt u₀.gp)
  have f₁ : 1≤a*S₀ r 1 := f
  have f₂ : g≤g*vertical b c C₀ Y₀ r := g₀
  have u:=le_trans zero_le_one f₁
  have w:=le_trans (le_of_lt u₀.gp) f₂
  have j₀ : 1≤joint b c S₀ Y₀ r := by grind (ematch := 0)
  by_cases last₀ : L<x
  · have big:=tailLarge u₀.mult p₀ hr eq u₀.large u₀.limit last₀
    have y:=positiveTerms u w (le_trans zero_le_one j₀)
      (loadSign F₁.toEndArm hp hr₀) (loadSign F₂.toEndArm q₀ hr₀)
    have d:=mul_lt_mul_of_pos_right big hr
    have e:=mul_le_mul_of_nonneg_left z₀ (le_of_lt u₀.mult)
    apply (mul_le_mul_iff_of_pos_right hr).mp
    rw [show b*a*g*M₀ r*r=b*a*g*r*M₀ r by grind (ematch := 0),z _ hr₀]
    grind (ematch := 0)
  obtain ⟨y,o⟩:=axisExists u₀.dp v
  have target : x^2-1≤poly (a*S₀ r 1) (g*vertical b c C₀ Y₀ r)
      (joint b c S₀ Y₀ r) (F₁.Y p r) (F₂.Y (fun _ => 0) r) → B≤b*a*g*M₀ r := by
    intro k
    have :=mul_nonneg (le_of_lt u₀.mult) (show 0≤C₀ r 1-1 by grind (ematch := 0))
    apply (mul_le_mul_iff_of_pos_right hr).mp
    rw [show b*a*g*M₀ r*r=b*a*g*r*M₀ r by grind (ematch := 0),z _ hr₀,eq]
    grind (ematch := 0)
  by_cases low : e₀*x≤1
  · have e : r*B=x^2-1 := by grind (ematch := 0)
    have a₀ : 2*e₀≤1 := by
      rcases u₀.cases with l|l
      · rw [l.2.2.2] at low;grind (ematch := 0)
      have :=l.2.1
      grind (ematch := 0)
    exact target (commonEdge u₀.ep a₀ (le_antisymm low edge) h u w j₀
      (F₁.low p hp x r xr low hr₀ e) (F₂.low _ q₀ x r xr low hr₀ e))
  by_cases cost : 10000*(n:R)<d*x
  · obtain ⟨i₁,i₂⟩:=u₀.highGuard F₁.toEndArm F₂.toEndArm hp i j fee o hr₀ eq
      (by grind (ematch := 0)) edge
    obtain ⟨x₀,p₁⟩:=u₀.beyond v eq cost
    have c₀ : 0≤charge t n := by
      have :=u₀.growth.tp;have := u₀.growth.spend.1;unfold charge;grind (ematch := 0)
    have g₁ : a≤a*S₀ r 1 := g₂
    exact target (le_of_lt (high c₀ u₀.growth.spend.2 p₁ w₀ u w
      (by have :=u₀.sum;grind (ematch := 0)) x₀ i₁ i₂))
  have work:=main y (u₀.bandOut o (by grind (ematch := 0)) (by grind (ematch := 0)))
  have e : rate t d y=r := by
    have :=o.eq u₀.energy
    exact le_antisymm ((mul_le_mul_iff_of_pos_left p₀).mp (by grind (ematch := 0)))
      ((mul_le_mul_iff_of_pos_left p₀).mp (by grind (ematch := 0)))
  rw [e] at work
  exact work

end

theorem prepareUpper (hc : CompleteUnit R) (exp : Switch.BM.Exponential E₀)
    (u : Setup false n a g e₀ H s₀ D d₀ t h B₀ d s B L b)
    (path : Path b c J₀ Jc C₀ S₀ X₀ Y₀) (unit : ∀ x, Inside 1 x → J₀.w x=1)
    (id : Matches b c C₀ S₀ Y₀ P₀ T₀ V₀ W₀)
    (nodes : Nodes (band d n) δ τ n) (twice : Contact.Pairs τ n) :
    ∃ z ε, ∃ G₀ : Join.Grid E₀ n z d s L ε, ε*2^(120*n)≤1 ∧
      ∀ {mode : Boundary.Design R} {κ₁ κ₂ X Y K : R},
        ∀ (A₁ : ShortArm G₀ κ₁ X B K e₀ mode) (A₂ : ShortArm G₀ κ₂ Y B K e₀ mode),
          ∃ p, Deck (2*n) (64*z) p ∧ ∀ M₀ : R → R,
            (∀ r,0≤r → b*a*g*r*M₀ r=b*a*g*(C₀ r 1-1)+
              poly (a*S₀ r 1) (g*vertical b c C₀ Y₀ r)
                (joint b c S₀ Y₀ r) (A₁.Y p r) (A₂.Y (fun _ => 0) r)) →
            (∀ r,rate t d (-δ)<r → r<rate t d δ →
              Floor (b*a*g) B M₀ r (Marks d t n τ r)) ∧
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
  obtain ⟨p,k,o⟩:=u.plateauClock hc path m chart nodes twice sm
  refine ⟨p,k,?_⟩
  intro M₀ z
  refine ⟨?_,?_⟩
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
    have k₀:=o M₀ z y (z₀.patch p₁)
    refine ⟨k₀.1,?_,?_⟩
    · intro eq
      obtain ⟨j,l,h⟩:=k₀.2.mp eq
      exact ⟨j,l,by rw [h]⟩
    rintro ⟨j,l,h⟩
    rw [h]
    exact (o M₀ z _ ((u.nodes nodes).inside _ l).1).2.mpr ⟨j,l,rfl⟩
  intro r x hr xr edge eq
  exact u.rateUpper A₁ A₂ path k a₀ m.cross.cap (le_trans fee supply.tiny)
    z (fun y v => (o M₀ z y v).1) hr xr edge eq

#print axioms prepareUpper
end Optical.Taper.Fixed
