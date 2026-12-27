import ContrastLeg
import ContrastFrame
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace Contrast
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}
open YLow Short.RI Short.Vol Prism.JunctionLink
variable {w₀ w₁ w₂:R → R} {hc:CompleteUnit R} {M₀: R → Jet R}
variable {X₀ Y₀:Nat → R → R}

def main (E:R → R) (b c x y z:R) :=
  base E 1 z*cos E x z*cos E y z + sin E 1 z*sin E x z*cos E y z +
  cos E b z*sin E c z*sin E y z*cos E x z +
  sin E b z*sin E c z*(z^2*sin E x z)*sin E y z

def bottom (E:R → R) (x y z:R) := cos E x z*cos E y z

theorem floorCos (e:Switch.BM.Exponential E) (z x:R) : 1≤cos E x z := by
  have := e.lower (z*x);have := e.lower (-(z*x))
  have := Clear.twiceC E z x;unfold cos;grind

theorem bottomPos (e:Switch.BM.Exponential E) (z x y:R) : 1≤bottom E x y z := by
  have := YLow.product zero_le_one zero_le_one (floorCos e z x) (floorCos e z y)
  unfold bottom;grind

structure Build (E:R → R) (K b c x y:R) (f:R → R) (X Y:Nat → R → R) : Prop where
  num : Pure X
  den : Pure Y
  n : Packet K 4 (X 0) (main E b c x y)
  d : Packet K 2 (Y 0) (bottom E x y)
  pos : ∀ r,0≤r → 0<Y 0 r
  eq : ∀ r,0<r → X 0 r=f r*Y 0 r

theorem full (hc:CompleteUnit R) (e:Switch.BM.Exponential E) (g:Packet K 4 f (main E b c x y))
    (d:Packet K 2 w₀ (bottom E x y)) (eq:∀ r,0<r → f r=w₁ r*w₀ r) :
    ∃ X Y,Build E K b c x y w₁ X Y := by
  obtain ⟨X,p,u⟩ := g.abs;obtain ⟨Y,q,v⟩ := d.abs
  refine ⟨X,Y,p,q,g.congr (fun x l=>(u x l).symm) (by intros;rfl),
    d.congr (fun x l=>(v x l).symm) (by intros;rfl),?_,?_⟩
  · intro r l
    have h : 0≤Y 0 r-1 := by
      apply ArmAbs.extendNonneg ((q.1 0).sub (D.const 1)) _ l
      intro t j
      obtain ⟨z,a,k⟩ := DiskProof.positiveRoot hc j
      have s := le_trans (bottomPos e z x y) (d.bound z a).2.1
      rw [k,←v t j] at s;grind
    grind
  intro r j;rw [u r j,v r j,eq r j]

theorem endLeg (hc:CompleteUnit R) (e:Switch.BM.Exponential E)
    (d:Density x w₁) (u:∀ t,Inside x t → w₁ t≤K) (j:0≤x) (l:1≤K)
    (a:EndData x w₁ M₀) :
    ∃ A B:R → R, Packet K 1 A (sin E x) ∧ Packet K 1 B (cos E x) ∧
      ∀ r,0<r → A r=(M₀ r).v*B r := by
  obtain ⟨C,S,p⟩ := regPair hc j d
  obtain ⟨z,q⟩ := caps hc e p l u j
  exact ⟨_,_,z,q,fun r h=>identifyArm hc j d p a h⟩

theorem build (hc:CompleteUnit R) (e:Switch.BM.Exponential E)
    (g:Arbor.Medium w₀ w₁ w₂ b c x y K) :
    ∃ X Y, Build E K b c x y (g.meanTable hc 0) X Y := by
  obtain ⟨hb,hl,unit,l₁,l₂⟩ := g.lengths
  obtain ⟨s,h₁,h₂⟩ := g.floor
  obtain ⟨q,i⟩ := arm hc l₁ h₁ g.ceiling.2.1
  obtain ⟨v,j⟩ := arm hc l₂ h₂ g.ceiling.2.2
  obtain ⟨C,S,A,B,P,T,V,W,o,z⟩ := regPath hc s hb hl unit
  obtain ⟨a,d,p,q₁,e₁⟩ := endLeg hc e h₁ g.ceiling.2.1 l₁ g.bound i
  obtain ⟨h,k,t,q₂,e₂⟩ := endLeg hc e h₂ g.ceiling.2.2 l₂ g.bound j
  have m := offset hc e o.full g.bound g.ceiling.1 (endpoint zero_le_one)
    (f:=fun r=>(P r).v) (fun r l=>(z.identify r l).1)
  have w := (legs hc e o.full g.bound g.ceiling.1 (endpoint zero_le_one)).2
  obtain ⟨u₁,u₂⟩ := legs hc e o.full g.bound g.ceiling.1 (x:=b) ⟨hb,by grind⟩
  have u₃ := (legs hc e o.suffix g.bound (fun x j=>g.ceiling.1 (b+x)
    ⟨by have := j.1;grind,by have := j.2;grind⟩) (endpoint (le_of_lt hl))).2
  have n := ((((m.mul q₁).mul q₂).upper.add (((w.mul p).mul q₂).upper)).add
    (((u₁.mul u₃).mul t).mul q₁)).add (((u₂.mul u₃).mul ((rate g.bound).mul p)).mul t)
  refine full hc e n (q₁.mul q₂) ?_
  intro r l
  have a₀ := (g.solved hc).1.expected r l
  have r₀ := le_of_lt l
  have y₀ := only hc s i j hb hl unit r₀ a₀ (positiveMean i j hc hb hl unit o z l)
  change g.meanTable hc 0 r=(P r).v+(T r).v*(q r).v+
      ((V r).v+(W r).v*(r*(q r).v))*(v r).v at y₀
  obtain ⟨_,c₀,d₀,t₀⟩ := z.identify r r₀
  rw [y₀,e₁ _ l,e₂ _ l,c₀,d₀,t₀]
  grind
#print axioms build
end Contrast
