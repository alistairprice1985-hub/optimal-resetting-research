import SmoothSelect
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper.PolynomialArms
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

open Prism.JunctionLink Short.Vol Short.RI Arbor
variable {L₁ L₂ : R} {qs : List R} {E₀ : R → R}

/-- A length-normalized target for the fourth power of the number of minima.
    The proof uses only unit density along the path. -/
def Many (hc : CompleteUnit R) (b c L₁ L₂ K score : R) :=
  ∃ w v : R → R, Bern.Polynomial w ∧ Bern.Polynomial v ∧ ∃ g : Medium flat w v b c L₁ L₂ K,
    ∃ qs : List R,qs.Nodup ∧ (∀ r∈qs,Global (physicalMean g hc) r) ∧
      1≤qs.length ∧ score≤10^160*(qs.length:R)^4

theorem trivialCount (hc : CompleteUnit R) (kp : 1≤K) (i : 0<b)
    (j : 0<c) (u : b+c=1) (p : 0≤L₁) (q : 0≤L₂) (small : A≤10^160) :
    Many hc b c L₁ L₂ K A := by
  let g : Medium flat flat flat b c L₁ L₂ K :=
    ⟨⟨uniform R,⟨regularC 1,fun _ _ => le_refl _⟩,regularC 1,fun _ _ => le_refl _⟩,
      ⟨fun _ _ => kp,fun _ _ => kp,fun _ _ => kp⟩,le_of_lt i,j,u,p,q⟩
  obtain ⟨x,z⟩:=(canonical hc g).attained
  refine ⟨flat,flat,.const 1,.const 1,g,[x],by simp,?_,by simp,?_⟩
  · intro r e
    have t : r=x:=by simpa using e
    rw [t];exact z
  rw [show [x].length=1 from rfl,Semiring.natCast_one,Semiring.one_pow,Semiring.mul_one]
  exact small

theorem lowerCount (hc : CompleteUnit R) (exp : Switch.BM.Exponential E₀)
    (kp : 1≤K) (bp : 0<b) (cp : 0<c) (unit : b+c=1) (small : 2*b≤1)
    (first : 2*b≤L₁) (second : 2*b≤L₂)
    (room : k=0 ∨ 2*b=1 ∧ (2:R)^k≤K ∧ (2:R)^k≤L₁ ∧ (2:R)^k≤L₂) :
    Many hc b c L₁ L₂ K (K*b^2*(1+(k:R))^2) := by
  have l : 1≤b⁻¹:=(mul_le_mul_iff_of_pos_left bp).mp (by
    rw [Field.mul_inv_cancel (by grind)];grind)
  have hh (x : R) (p : 2*b≤x) : 2≤b⁻¹*x ∧ x≤b⁻¹*x := by
    constructor
    · apply (mul_le_mul_iff_of_pos_left bp).mp
      rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by grind)];grind
    have :=mul_le_mul_of_nonneg_right l (show 0≤x by grind);grind
  have f:=hh L₁ first
  have s:=hh L₂ second
  have e : k=0 ∨ (2*b=1 ∧ (2:R)^k≤K ∧ (2:R)^k≤b⁻¹*L₁ ∧ (2:R)^k≤b⁻¹*L₂) := by
    rcases room with r | ⟨a,j,v,w⟩
    · exact Or.inl r
    exact Or.inr ⟨a,j,le_trans v f.2,le_trans w s.2⟩
  rcases harvest hc exp k bp small kp f.1 s.1 e with a|⟨m,H,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
  · exact trivialCount hc kp bp cp unit (by grind) (by grind) a
  obtain ⟨x,y,B,_,w,_,_,a⟩:=select hc exp kp bp cp unit small rfl h₁ h₂ h₃ h₄ h₅ h₆ h₇
  obtain ⟨qs,r,v,t⟩:=chooseDistinct w m
  obtain ⟨w,v₁,p₁,p₂,g,p,_⟩:=a qs r t
  exact ⟨w,v₁,p₁,p₂,g,qs,v,fun _ l => (p _).mpr l,by rw [r];exact h₁,by rw [r];exact h₈⟩

#print axioms lowerCount

end Optical.Taper.PolynomialArms
