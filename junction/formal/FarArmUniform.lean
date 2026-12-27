import FarArmHigh
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Moments
namespace FarArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e h i j k l p q r s t u v x y z A B C D H K L M N P Q T W X Y Z δ ε μ : R}
variable {i₀ j₀ n : Nat} {f g F G E U V W₀ w₀ w₁ w₂ : R → R}

open Arbor Prism.JunctionLink Contrast
variable {hc : CompleteUnit R} {g₀ : Medium w₀ w₁ w₂ b c d e K}
variable {m : Nat→R→R}

def Rigid (f : R→R) :=
  (∃ m:Nat→R→R, ArmAbs.Chain m ∧ (∀ r,0≤r → m 0 r=f r) ∧ ArmAbs.Report m 1 ∧
    ∀ r,0≤r → m 1 r=0 → 0<m 2 r) ∧
  ∃ x,Global f x ∧ ∀ y,Well f y → y=x

theorem rigid (v : Result g₀ hc f) (o : Contrast.Ident m (g₀.meanTable hc 0))
    (h : ∀ r,0≤r → m 1 r=0 → 0<m 2 r) : Rigid f := by
  obtain ⟨x,w⟩:=v.attained
  have t : ArmAbs.Report m 1:=upward hc o.1 h
  refine ⟨⟨m,o.1,fun _ i=>o.value v i,t,h⟩,x,w,?_⟩
  intro y q
  apply Classical.byContradiction
  intro k
  obtain ⟨M,a⟩:=physical hc g₀
  have j (s : R) (l : 0≤s) : f s=val M s:=
    ((v.spatial _ l _).mp ((a.spatial _ l _).mpr rfl)).symm
  have u (s : R) (l : Well f s) : Well (val M) s:=by
    obtain ⟨p,r,d,b⟩:=l
    refine ⟨p,r,d,?_⟩
    intro z c₀ i v
    rw [←j s p,←j z c₀]
    exact b z c₀ i v
  obtain ⟨s,G,r⟩:=a.wellRoots (l:=[y,x]) (by simp [k]) (by
    intro p l
    simp at l
    rcases l with rfl|rfl
    · exact u _ q
    exact u _ w.well)
  have bound : required [y,x] ≤ 1:=by
    apply t (t:=s) (F:=G)
    refine ⟨fun i a=>⟨le_of_lt (r.range i a).1,(r.range i a).2⟩,r.mono,?_⟩
    intro i j a b e
    have h₀:=r.vanish i j a b e
    unfold Stationary at *
    rw [o.native _ (r.range i (by omega)).1,h₀,Semiring.mul_zero]
  unfold required at bound
  split at bound <;>simp at bound

theorem uniform (hc : CompleteUnit R) :
    ∃ H L:R,1<H ∧ 0<L ∧ ∀ {b c d e K:R} {w₀ w₁ w₂:R→R}
      (g:Medium w₀ w₁ w₂ b c d e K), K≤H →
      Conclusion (physicalMean g hc) ∧ ((L≤d ∨ L≤e) → Rigid (physicalMean g hc)) := by
  obtain ⟨E,e₀⟩:=Switch.BM.existsExp hc
  obtain ⟨L,J,p,q,s⟩:=outside hc (high hc)
  obtain ⟨I,a,j⟩:=lowContrast hc
  obtain ⟨t,b,c,d⟩:=smaller (show 0<J-1 by grind) (show 0<I-1 by grind)
  obtain ⟨w,u,h,l⟩:=smaller b zero_lt_one
  refine ⟨1+w,L,by grind,p,?_⟩
  intro b c d e K w₀ w₁ w₂ g y
  refine ⟨j g (by grind) (canonical hc g),?_⟩
  intro v
  obtain ⟨m,o⟩:=Contrast.ladder hc e₀ g
  exact rigid (canonical hc g) o (s g o (by grind) (by grind) v)
#print axioms uniform
end FarArm

