import ContrastMoving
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
open Correct
variable {X₀ Y₀:Nat → R → R} {U₀ V₁:Nat → Nat → R → R}

abbrev Family (R:Type) := Option Nat → R → R

def Fits (A:Family R) := Across (fun i=>A (some i)) (A none)
variable {A₀ B₀:Family R}
theorem Fits.add (a:Fits A₀) (b:Fits B₀) : Fits (fun i x=>A₀ i x+B₀ i x) :=
  fun p q l=>(a p q l).add (b p q l)
theorem Fits.mul (a:Fits A₀) (b:Fits B₀) : Fits (fun i x=>A₀ i x*B₀ i x) :=
  fun p q l=>(a p q l).mul (b p q l)
theorem Fits.neg (a:Fits A₀) : Fits (fun i x=> -A₀ i x) :=
  fun p q l=>limNeg (a p q l)
theorem Fits.inv (a:Fits A₀) (u:∀ x,0≤x → 0<A₀ none x) : Fits (fun i x=>(A₀ i x)⁻¹) :=
  fun p q l=>limInv (a p q l) (u _ p)

abbrev Bundle (R:Type) := Nat → Family R

structure Pair (X Y:Bundle R) : Prop where
  num : ∀ k i,D (X k i) (X (k+1) i)
  den : ∀ k i,D (Y k i) (Y (k+1) i)
  pos : ∀ i x,0≤x → 0<Y 0 i x
  a : ∀ k,Fits (X k)
  b : ∀ k,Fits (Y k)

inductive Ladder (X Y:Bundle R) : Family R → Prop where
  | src (i:Nat) : Ladder X Y (X i)
  | den (i:Nat) : Ladder X Y (Y i)
  | reci : Ladder X Y (fun i x=>(Y 0 i x)⁻¹)
  | neg {f} : Ladder X Y f → Ladder X Y (fun i x=> -f i x)
  | add {f g} : Ladder X Y f → Ladder X Y g → Ladder X Y (fun i x=>f i x+g i x)
  | mul {f g} : Ladder X Y f → Ladder X Y g → Ladder X Y (fun i x=>f i x*g i x)

variable {X₁ Y₁:Bundle R}
theorem Ladder.fit (s:Pair X₁ Y₁) (a:Ladder X₁ Y₁ A₀) : Fits A₀ := by
  induction a with
  | src i => exact s.a i
  | den i => exact s.b i
  | reci => exact Fits.inv (s.b 0) (s.pos none)
  | neg _ a => exact a.neg
  | mul _ _ a b => exact a.mul b
  | add _ _ a b => exact a.add b

theorem Ladder.step (s:Pair X₁ Y₁) (a:Ladder X₁ Y₁ A₀) :
    ∃ g, (∀i,D (A₀ i) (g i)) ∧ Ladder X₁ Y₁ g := by
  induction a with
  | src i => exact ⟨_,s.num i,.src _⟩
  | den i => exact ⟨_,s.den i,.den _⟩
  | reci => exact ⟨_,fun i=>RI.reciprocalD (s.den 0 i) (s.pos i),.mul (.mul (.neg (.den _)) .reci) .reci⟩
  | @neg f a ih =>
    obtain ⟨g,d,v⟩ := ih
    refine ⟨_,?_,v.neg⟩
    intro i
    have u : (fun x=> -f i x)=fun x=>0-f i x := by funext;grind
    change D (fun x=> -f i x) _; rw [u];apply ((D.const 0).sub (d i)).eq;intros;grind
  | add a b x y =>
    obtain ⟨_,d,v⟩ := x
    obtain ⟨_,e,w⟩ := y
    exact ⟨_,fun i=>(d i).add (e i),v.add w⟩
  | mul a b x y =>
    obtain ⟨_,d,v⟩ := x
    obtain ⟨_,e,w⟩ := y
    exact ⟨_,fun i=>(d i).mul (e i),(v.mul b).add (a.mul w)⟩

theorem Pair.quotient (s:Pair X₁ Y₁) :
    ∃ M:Bundle R, (∀ i,ArmAbs.Chain (fun k=>M k i)) ∧ (∀ k,Fits (M k)) ∧
      ∀ i x,0≤x → X₁ 0 i x=M 0 i x*Y₁ 0 i x := by
  let A := {f // Ladder X₁ Y₁ f}
  let step := fun a:A => (⟨Classical.choose (a.property.step s),
    (Classical.choose_spec (a.property.step s)).2⟩:A)
  let t : Nat → A := Nat.rec (motive:=fun _=>A)
    ⟨_,Ladder.mul (.src 0) .reci⟩ (fun _ v=>step v)
  refine ⟨fun i=>(t i).val,fun i k=>(Classical.choose_spec ((t k).property.step s)).1 i,
    fun k=>(t k).property.fit s,?_⟩
  intro i x l
  change X₁ 0 i x=X₁ 0 i x*(Y₁ 0 i x)⁻¹*Y₁ 0 i x
  rw [Semiring.mul_assoc,Field.inv_mul_cancel (by have := s.pos i x l;grind),Semiring.mul_one]
end Contrast
