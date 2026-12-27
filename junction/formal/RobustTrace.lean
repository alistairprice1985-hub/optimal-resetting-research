import RegSign
import RegLayer
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI
namespace Robust
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v A B C D H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ q : R}
variable {j i n m k : Nat} {f g w F G U J : R → R}


structure Trace (w : R → R) (L K r ρ : R) (f g : R → R) : Prop where
  src : Segment w L K
  rate : 0≤r
  f0 : f 0=1
  g0 : g 0=ρ
  gL : g L=0
  positive : 0<ρ
  ff : ∀ x, Inside L x → 0≤f x
  gg : ∀ x, Inside L x → 0≤g x
  dF : Pr L f (fun x => -r*g x)
  dG : Pr L g (fun x => -(w x*f x))

theorem trace {s₀ : Segment w L K} (p : Solver s₀) (l : 0≤r) :
    Trace w L K r (p.model.rho r) (p.f r).val (s₀.tail (p.f r)).val := by
  have hc := s₀.complete
  let X := p.f r
  have z : s₀.Strong r X one := p.equation r l one
  have eq (t : R) (ht : Inside L t) : X.val t=1-r*(s₀.green X).val t := by
    have h : X.val t+r*(s₀.green X).val t=1 := z t ht
    grind
  refine ⟨s₀,l,?_,?_,s₀.tailR _,p.rhoPositive l,fun _ i => p.nn l i,
    fun _ i => p.tail_nn l i,?_,s₀.tailD _⟩
  · change X.val 0=1
    rw [eq _ ⟨le_refl _,le_of_lt s₀.len⟩,s₀.greenL]; grind
  · rw [s₀.tailL,p.agrees l X z]
    rw [jsym]; rfl
  apply (((Pr.const hc 1).minus ((s₀.greenD X).scale hc r) hc).change eq).eq hc
    ((s₀.greenD X).ok.scale (-r))
  intro t _; grind

namespace Trace
variable (z₀ : Trace w L K r ρ f g)
include z₀
theorem downF (a₀ : 0≤a) (l : a≤b) (u : b≤L) : f b≤f a := by
  have j := z₀.src.complete
  have k := rise j (z₀.dF.scale j (-1)) a₀ l u (by
    intro x i m;have := mul_nonneg z₀.rate (z₀.gg x ⟨by grind,by grind⟩);grind)
  grind

theorem downG (a₀ : 0≤a) (l : a≤b) (u : b≤L) : g b≤g a := by
  have j := z₀.src.complete
  have k := rise j (z₀.dG.scale j (-1)) a₀ l u (by
    intro x i m
    have v : Inside L x := ⟨by grind,by grind⟩
    have := mul_nonneg (z₀.src.nn _ v) (z₀.ff x v);grind)
  grind

theorem cap (v : Inside L x) : f x≤1 := by
  have := z₀.downF (le_refl 0) v.1 v.2;rw [z₀.f0] at this;exact this

theorem fRange (v : Inside L x) : x*r*g x≤1-f x ∧ 1-f x≤x*r*ρ := by
  have b₀ := z₀.dF.increment z₀.src.complete (le_refl 0) v.1 v.2
    (x:=-r*ρ) (y:=-r*g x) (by
      intro y i j
      have w₁ := z₀.downG (le_refl _) i (le_trans j v.2)
      rw [z₀.g0] at w₁
      have := mul_le_mul_of_nonneg_left w₁ z₀.rate
      have := mul_le_mul_of_nonneg_left (z₀.downG i j v.2) z₀.rate
      grind)
  rw [z₀.f0] at b₀;grind

theorem gRange (p : 0≤a) (l : a≤b) (u : b≤L)
    (d : ∀ x, a≤x → x≤b → w x≤C) : g a-g b≤(b-a)*C := by
  have j := z₀.dG.increment z₀.src.complete p l u (x:=-C) (y:=0) (by
    intro y i k
    have v : Inside L y := ⟨by grind,by grind⟩
    have := mul_nonneg (z₀.src.nn _ v) (z₀.ff y v)
    have := mul_le_mul_of_nonneg_left (z₀.cap v) (z₀.src.nn _ v)
    have := d y i k;grind)
  grind

theorem size : ρ≤L*K := by
  have h := z₀.gRange (le_refl _) (le_of_lt z₀.src.len) (le_refl _)
    (fun x a b => z₀.src.upper x ⟨a,b⟩)
  rw [z₀.g0,z₀.gL] at h; grind
end Trace
end Robust
