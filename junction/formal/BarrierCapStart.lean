import BarrierCapFreeze
import BarrierCapData
import BarrierCapSurvival
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Vol Short.RI YLow Moments
namespace BarrierCap
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z r s t u v A B K L M q ε : R} {n k i j : Nat}
variable {f g h w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {P S V W X Y : R → Jet R}

theorem Data.swap (o : Data f A B) : Data f B A := by
  obtain ⟨P,S,V,W,X,Y,p,u,a,b,h⟩ := o.path
  refine ⟨P,V,S,W,Y,X,p,⟨u.v,u.s,u.w,u.vpos,u.spos⟩,b,a,?_⟩
  intro r hr
  rw [h r hr]
  exact congrArg Jet.v (Short.swap r _ _ _ _ _ _)

theorem Data.small (o : Data f A B) (hc : CompleteUnit R)
    (nn : 0≤A) (l : 0<x) (j : x<y) (k : y<z)
    (m₁ : f x=M) (m₂ : f z=M) (m₃ : (1+ε)*M≤f y) (mp : 0<M) : ε≤A*z := by
  obtain ⟨P,S,V,W,X,Y,p,u,a,b,h⟩ := o.path
  rw [h x l] at m₁
  rw [h z (by grind)] at m₂
  rw [h y (by grind)] at m₃
  exact shortBarrier hc p u.s u.v u.w u.vpos a b.response nn l j k m₁ m₂ m₃ mp

theorem Data.step (o : Data f A B) (hc : CompleteUnit R)
    (l : 0<x) (j : x<y) (k : y<z)
    (m₂ : f z=M) (m₃ : q*M≤f y) (mp : 0<M) (qt : 1≤q) : q*x≤z := by
  obtain ⟨P,S,V,W,X,Y,p,u,a,b,h⟩ := o.path
  have v := rising hc p u a b (show 0≤y by grind) k
  rw [←h y (by grind),←h z (by grind),m₂] at v
  have w := mul_le_mul_of_nonneg_left m₃ (show 0≤y by grind)
  have s := mul_le_mul_of_nonneg_right (le_of_lt j) (mul_nonneg (show 0≤q by grind) (le_of_lt mp))
  apply (mul_le_mul_iff_of_pos_right mp).mp
  grind

open Arbor
theorem extract (hc : CompleteUnit R) (o : Solution w₀ w₁ w₂ b c d e K m)
    (l : 0<d) (j : 0<e) : Data (m 0) (K*d^2) (K*e^2) := by
  obtain ⟨a,g,h⟩ := o.1.floor
  obtain ⟨_,p,q⟩ := o.1.ceiling
  obtain ⟨i,k,r,_⟩ := o.1.lengths
  exact data hc ⟨hc,l,g,p⟩ ⟨hc,j,h,q⟩ a i k r o.1.expected

theorem start (hc : CompleteUnit R) (o : Solution w₀ w₁ w₂ b c d e K m)
    (l : 0<d) (j : 0<e) (hk : 1≤K) (sel : L=1 ∨ L=d ∨ L=e)
    (h : 0<ε) (u : ε≤1) (g : ∀ r,0<r → M≤m 0 r)
    (i : 0<x) (v : x<y) (w : y<z)
    (m₁ : m 0 x=M) (m₂ : m 0 z=M) (m₃ : (1+ε)*M≤m 0 y) :
    ε≤8000*(K*L^2)*z := by
  have p := survival hc o
  have mp : 0<M := m₁ ▸ p.1 _ i
  have cap := extract hc o l j
  have nn : 0≤K := by grind
  rcases sel with hl|hl|hl
  · have diff := p.2 x y i v
    rw [m₁] at diff
    have := longBarrier i v w mp (ceiling hc o hk g) h u m₃ diff
    rw [hl]; grind
  · have := cap.small hc (mul_nonneg nn (High.pow_nn (le_of_lt l) 2)) i v w m₁ m₂ m₃ mp
    rw [hl]; grind
  · have := cap.swap.small hc (mul_nonneg nn (High.pow_nn (le_of_lt j) 2)) i v w m₁ m₂ m₃ mp
    rw [hl]; grind
end BarrierCap
