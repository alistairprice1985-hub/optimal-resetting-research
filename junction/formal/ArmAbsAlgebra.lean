import ArmAbsSeries
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace ArmAbs
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}
variable {X₀ Y₀ : Nat → R → R}
open Variation

/-- The derivative-stable algebra used to choose the complete smooth quotient. -/
inductive Algebra (X Y:Nat → R → R) : (R → R) → Prop where
  | src (i:Nat) : Algebra X Y (X i)
  | den (i:Nat) : Algebra X Y (Y i)
  | reci : Algebra X Y (fun x=>(Y 0 x)⁻¹)
  | neg {f} : Algebra X Y f → Algebra X Y (fun x=> -f x)
  | add {f g} : Algebra X Y f → Algebra X Y g → Algebra X Y (fun x=>f x+g x)
  | mul {f g} : Algebra X Y f → Algebra X Y g → Algebra X Y (fun x=>f x*g x)

theorem Algebra.step (s:Smooth X₀ Y₀) (h:Algebra X₀ Y₀ f) :
    ∃ g, D f g ∧ Algebra X₀ Y₀ g := by
  induction h with
  | src i => exact ⟨_,s.num i,.src _⟩
  | den i => exact ⟨_,s.den i,.den _⟩
  | reci => exact ⟨_,RI.reciprocalD (s.den 0) (s.pos 0),.mul (.mul (.neg (.den _)) .reci) .reci⟩
  | @neg f a ih =>
    obtain ⟨g,d,v⟩ := ih
    refine ⟨_,?_,v.neg⟩
    have u : (fun x=> -f x)=fun x=>0-f x := by funext;grind
    rw [u];apply ((D.const 0).sub d).eq;intros;grind
  | add a b x y =>
    obtain ⟨_,d,v⟩ := x
    obtain ⟨_,e,w⟩ := y
    exact ⟨_,d.add e,v.add w⟩
  | mul a b x y =>
    obtain ⟨_,d,v⟩ := x
    obtain ⟨_,e,w⟩ := y
    exact ⟨_,d.mul e,(v.mul b).add (a.mul w)⟩

theorem quotient (s:Smooth X₀ Y₀) :
    ∃ M:Nat → R → R, (∀ i,D (M i) (M (i+1))) ∧
      ∀ x,0≤x → X₀ 0 x=M 0 x*Y₀ 0 x := by
  let A := {f // Algebra X₀ Y₀ f}
  let step := fun a:A => (⟨Classical.choose (a.property.step s),
    (Classical.choose_spec (a.property.step s)).2⟩:A)
  let t : Nat → A := Nat.rec (motive:=fun _=>A)
    ⟨_,Algebra.mul (.src 0) .reci⟩ (fun _ v=>step v)
  refine ⟨fun i=>(t i).val,fun i=>(Classical.choose_spec ((t i).property.step s)).1,?_⟩
  intro x l
  change X₀ 0 x=X₀ 0 x*(Y₀ 0 x)⁻¹*Y₀ 0 x
  rw [Semiring.mul_assoc,Field.inv_mul_cancel (by have := s.pos 0 x l;grind),Semiring.mul_one]
end ArmAbs
