import SemigroupSlope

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

def Lip (L K:R) (f:R → R) :=
  ∀ x y,0≤x → x≤y → y≤L → -(K*(y-x))≤f y-f x ∧ f y-f x≤K*(y-x)

structure SmoothTree (c b d e K:R) (U:Arbor.Tree R) : Prop where
  tr : Lip c K U.trunk
  br : Lip b K U.bridge
  ba : Lip d K U.back
  si : Lip e K U.side

theorem Track.smooth (clk : Clock d r h) (p : Track c b d e h⁻¹ r W P)
    (w : P 0=unit R) (m : (1+r)*B=1) (eq : Equation c b d e (1+r) W (unit R) V H)
    (nn : Each c b d e V) (bd : Size c b d e B V) (j : 0<C)
    (n:Nat) (z : C*(((n+1:Nat):R)*h)+C≤B) (l : a≤C*(((n+1:Nat):R)*h))
    (ap : 0<a) (cp : 0<c) (kw : Size c b d e K W) (kp : 0<K)
    (ub : H.trunk 0≤a*M) (mp : 0≤M) :
    SmoothTree c b d e (M+(c+b+d+e)*(K*r)) (P (n+1)) := by
  obtain ⟨F,q⟩ := p n
  have hc := clk.hc
  have zn : 0≤(P n).back 0 := (p.unitControl clk w n (.back 0 ⟨le_refl _,clk.base⟩)).1
  have g (o:Spot c b d e) := (p.unitControl clk w n o).2
  have b₀ : F.trunk 0≤M := by
    have x := eq.trunk.position.minus (q.trunk.position.scale hc a) hc
    have y := eq.trunk.slope.minus (q.trunk.slope.scale hc a) hc
    have z₁ := baseSlope hc cp x y (by rw [eq.target,q.target];grind) (by
      intro t i
      have r₁ := p.wall clk w m eq nn bd j (n+1) z (.trunk t i)
      have r₂ := mul_le_mul_of_nonneg_right l (p.unitControl clk w (n+1) (.trunk t i)).1
      dsimp only [Spot.get] at r₁ r₂
      grind)
    apply (mul_le_mul_iff_of_pos_left ap).mp
    grind
  have f := driftControl ⟨eq.trunk.length,eq.bridge.length,eq.back.length,eq.side.length⟩
    (mul_nonneg (le_of_lt kp) clk.charge) mp b₀
    (drift hc q.trunk kw.t clk.inv clk.charge zn (fun x i => g (.trunk x i)))
    (drift hc q.bridge kw.j clk.inv clk.charge zn (fun x i => g (.bridge x i)))
    (drift hc q.back kw.k clk.inv clk.charge zn (fun x i => g (.back x i)))
    (drift hc q.side kw.a clk.inv clk.charge zn (fun x i => g (.side x i)))
    q.joined q.reflecting
  exact ⟨fun _ _ => q.trunk.position.lip hc f.t,fun _ _ => q.bridge.position.lip hc f.j,
    fun _ _ => q.back.position.lip hc f.k,fun _ _ => q.side.position.lip hc f.a⟩

theorem Frame.survivalSmooth (D₀ : Frame c b d e r W) (cp : 0<c) (tp : 0<t) :
    ∃ M,0<M ∧ thin (fun h => SmoothTree c b d e M (D₀.seq (unit R) h (tick h t))) := by
  obtain ⟨B,V,H,i,m,q,f,g⟩ := D₀.barrier
  obtain ⟨K,k,l⟩ := boundedTree (show RegTree c b d e W from
    ⟨D₀.net.trunk.variation,D₀.net.bridge.variation,D₀.net.back.variation,D₀.net.side.variation⟩)
  obtain ⟨C,j,v⟩ := splitTol i (show 0<1+t by grind)
  obtain ⟨δ,o,y⟩ := splitTol tp (show (0:R)<2 by grind)
  obtain ⟨A,b₁,w⟩ := q.trunk.position.ok.bound
  obtain ⟨M,mp,z⟩ := splitTol b₁ (mul_pos j o)
  obtain ⟨i₁,i₂,i₃,i₄⟩ := D₀.net.lengths
  have x := mul_nonneg (show 0≤c+b+d+e by grind)
    (mul_nonneg (le_of_lt k) D₀.charge)
  refine ⟨M+(c+b+d+e)*(K*r),by grind,?_⟩
  have ready : thin (Clock d r) := Clock.live D₀.comp i₃ D₀.charge (fun _ h => h)
  have sm : thin (fun h => h≤δ) := ⟨δ,o,fun _ _ h => h⟩
  apply initial.enlarge _ _ (initial.pair _ _ ready sm)
  rintro h ⟨u,s⟩
  obtain ⟨e₁,e₂⟩ := tickAt D₀.comp u.pos (le_of_lt tp)
  generalize tick h t = n at e₁ e₂ ⊢
  cases n with
  | zero => grind
  | succ n =>
    apply (D₀.walk _ (unitReg _ _ _ _) h u).smooth u (D₀.start _ _) m q f g j n
      (by have := mul_le_mul_of_nonneg_left e₁ (le_of_lt j);grind)
      (mul_le_mul_of_nonneg_left (show δ≤_ by grind) (le_of_lt j)) (mul_pos j o)
      cp l k _ (le_of_lt mp)
    rw [z]
    exact (w 0 ⟨le_refl _,i₁⟩).2

end Stopped
