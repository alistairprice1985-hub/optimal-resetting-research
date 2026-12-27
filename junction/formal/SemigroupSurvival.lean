import SemigroupResolvent

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Stopped
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e r s t u v x y z h l B C D X Y K L M α β γ δ ε η τ : R} {i j k n m : Nat}
variable {f g F G S : R → R}
open Short.Vol Short.RI Arbor
variable {W U V H J T Z A A₀ A₁ X₀ X₁ : Arbor.Tree R}
variable {P Q : Nat → Arbor.Tree R}
variable {ρ : R → R} {N : Ultra R}
variable {D₀ : Frame c b d e r W}

def BelowG (c b d e : R) (U V : Arbor.Tree R) :=
  ∀ q:Spot c b d e, q.get U≤q.get V

theorem posAt (p : Each c b d e U) (q:Spot c b d e) : 0≤q.get U := by
  cases q with
  | trunk x i => exact p.1 x i
  | bridge x i => exact p.2.1 x i
  | back x i => exact p.2.2.1 x i
  | side x i => exact p.2.2.2 x i

theorem posOf (p : ∀ q:Spot c b d e, 0≤q.get U) : Each c b d e U :=
  ⟨fun x i => p (.trunk x i), fun x i => p (.bridge x i), fun x i => p (.back x i),
   fun x i => p (.side x i)⟩

theorem Spot.oneGet (q:Spot c b d e) : q.get (unit R)=1 := by cases q <;>rfl

theorem Track.unitControl (p : Track c b d e h⁻¹ r W P) (v : Clock d r h) (w : P 0=unit R)
    (n:Nat) (o:Spot c b d e) :
    0≤o.get (P n) ∧ o.get (P n)≤1 ∧ o.get (P (n+1))≤o.get (P n) := by
  have k:=p.bounded v zero_le_one (by rw [w];exact sizeUnit _ _ _ _) 1
  have q : Each c b d e (mix (-1) (P 0) (P (0+1))) := by
    rw [w];exact ⟨defect k.t,defect k.j,defect k.k,defect k.a⟩
  have l:= posAt ((p.mixIn p.shift v.hc (-1)).pos v.hc v.base v.charge v.cap v.inv q n) o
  rw [o.mixAt] at l
  exact ⟨posAt (p.pos v.hc v.base v.charge v.cap v.inv
    (posOf (by intro z;rw [w,z.oneGet];grind)) n) o,
    ((p.bounded v zero_le_one (by rw [w];exact sizeUnit _ _ _ _) n).atSpot o).2,by grind⟩


theorem Frame.barrier (D₀ : Frame c b d e r W) :
    ∃ B V H,0<B ∧ (1+r)*B=1 ∧ Equation c b d e (1+r) W (unit R) V H ∧
      Each c b d e V ∧ Size c b d e B V := by
  have z := D₀.charge
  have j : 0<1+r := by grind
  obtain ⟨V,H,g⟩ := D₀.net.solve D₀.comp (le_of_lt j) (unitReg _ _ _ _)
  obtain ⟨B,b₁,k⟩ := splitTol (zero_lt_one (R:=R)) j
  exact ⟨B,V,H,b₁,k,g,g.pos D₀.comp j (posOf (by intro o;rw [o.oneGet];grind)),
    sizeMajor g D₀.comp j (le_of_lt b₁) (by rw [k];exact sizeUnit _ _ _ _)⟩

theorem stopCharge (clk : Clock d r h)
    (x₀ : x≤1) (y₀ : y≤1) (z₀ : z≤1) (vp : v≤B) (m : (1+r)*B=1)
    (f : a*x≤u) (g : a*y≤v) (o : 0≤C) (p : 0≤a+C*h) (w : a+C*h+C≤B) :
    0≤1+(h⁻¹+1-(1+r))*u+(-(a+C*h))*((h⁻¹-r)*x+r*y+(h⁻¹+1-h⁻¹)*z) := by
  have k := clk.charge
  have t := mul_le_mul_of_nonneg_left f (show 0≤h⁻¹-r by have :=clk.cap;grind)
  have := mul_le_mul_of_nonneg_left g k
  have := mul_le_mul_of_nonneg_left vp k
  have := mul_le_mul_of_nonneg_left z₀ p
  have j : (h⁻¹-r)*x+r*y≤h⁻¹ := by
    have := mul_le_mul_of_nonneg_left x₀ (show 0≤h⁻¹-r by have :=clk.cap;grind)
    have := mul_le_mul_of_nonneg_left y₀ k
    grind
  have := mul_le_mul_of_nonneg_left j (mul_nonneg o (le_of_lt clk.pos))
  have := congrArg (fun v => C*v) (Field.mul_inv_cancel (a:=h) (by have :=clk.pos;grind))
  grind

theorem Track.wall (p : Track c b d e h⁻¹ r W P) (clk : Clock d r h) (w : P 0=unit R)
    (m : (1+r)*B=1) (eq : Equation c b d e (1+r) W (unit R) V H)
    (nn : Each c b d e V) (bd : Size c b d e B V) (j : 0<C)
    (n:Nat) (z : C*((n:R)*h)+C≤B) (o:Spot c b d e) :
    C*((n:R)*h)*o.get (P n)≤o.get V := by
  induction n generalizing o with
  | zero => have := posAt nn o;grind
  | succ n ih =>
    obtain ⟨A,f⟩ := p n
    have e₁ : C*(((n+1:Nat):R)*h)=C*((n:R)*h)+C*h := by rw [Semiring.natCast_succ];grind
    rw [e₁] at z ⊢
    let k := C*((n:R)*h)+C*h
    have hp := mul_pos j clk.pos
    have bp := mul_nonneg (le_of_lt j) (timeNN clk.pos n)
    have l := ih (by grind)
    let t := h⁻¹+1
    let a := combine (raiseEq eq t) (raiseEq f t) clk.hc (-k)
    have u : 0<t := by unfold t; have := clk.inv;grind
    suffices g : Each c b d e (mix (-k) V (P (n+1))) by
      have d₀ := posAt g o
      rw [o.mixAt] at d₀
      unfold k at d₀;grind
    apply a.pos clk.hc u
    apply posOf
    intro q
    rw [q.mixAt,q.mixAt,q.mixAt,q.feedAt,q.oneGet]
    let s : Spot c b d e := .back 0 ⟨le_refl _,clk.base⟩
    exact stopCharge clk (p.unitControl clk w n q).2.1 (p.unitControl clk w n s).2.1
      (p.unitControl clk w (n+1) q).2.1 (bd.atSpot s).2 m (l q) (l s)
      (le_of_lt j) (by grind) z

end Stopped
