import ContrastLow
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

open ArmAbs
variable {g₀:Arbor.Medium w₀ w₁ w₂ b c x y K}

theorem rootsBudget (p:Ident m (g₀.meanTable hc 0)) (h:ArmAbs.Report m 2)
    (u:Roots (Stationary (g₀.meanTable hc)) n t F) : n≤2 := by
  apply h (t:=t) (F:=F)
  refine ⟨fun i a=>⟨le_of_lt (u.range i a).1,(u.range i a).2⟩,u.mono,?_⟩
  intro i j a b e
  have q := u.vanish i j a b e
  unfold Stationary at *
  rw [p.native _ (u.range i (by omega)).1,q,Semiring.mul_zero]

def Conclusion (f:R → R) :=
  ArmAbs.Closed f 2 ∧ ∀ x y,0<x → 0<y → Well f x → Well f y → x=y

theorem wells (hc:CompleteUnit R) (e:Switch.BM.Exponential E)
    (g:Arbor.Medium w₀ w₁ w₂ b c x y K)
    (h:∀m,Ident m (g.meanTable hc 0) → ArmAbs.Report m 2)
    (a:Result g hc f) : Conclusion f := by
  obtain ⟨m,p⟩ := ladder hc e g
  have j : ArmAbs.Report m 2 := h _ p
  refine ⟨⟨m,p.1,fun _ l=>p.value a l,j⟩,?_⟩
  intro x y xp yp u v
  apply Classical.byContradiction
  intro d
  obtain ⟨X,z⟩ := Prism.JunctionLink.physical hc g
  have t (s:R) (q:0≤s) : f s=val X s :=
    ((a.spatial _ q _).mp ((z.spatial _ q _).mpr rfl)).symm
  have w (s:R) (q:Well f s) : Well (val X) s := by
    obtain ⟨i,r,l,b⟩ := q
    refine ⟨i,r,l,?_⟩
    intro y q₀ r₀ v₀
    rw [←t s i,←t y q₀]
    exact b y q₀ r₀ v₀
  obtain ⟨t,F,r⟩ := z.wellRoots (l:=[x,y]) (by simp [d]) (by
    intro s l
    simp at l
    rcases l with rfl|rfl
    · exact w _ u
    exact w _ v)
  have k := rootsBudget p j r
  have n : (0:R)∉[x,y] := by simp;grind
  unfold required at k
  rw [if_neg n] at k
  simp at k

theorem boundedContrast (hc:CompleteUnit R) (l:0<L) :
    ∃ H:R,1<H ∧ ∀ {b c x y K:R} {w₀ w₁ w₂:R → R} (g:Arbor.Medium w₀ w₁ w₂ b c x y K)
      {f:R → R}, K≤H → x≤L → y≤L → Result g hc f → Conclusion f := by
  obtain ⟨E,e⟩ := Switch.BM.existsExp hc
  obtain ⟨H,p,s⟩ := compactGap hc e (upperRate hc) l
  refine ⟨H,p,?_⟩
  intro b c x y K w₀ w₁ w₂ g f h i j r
  apply wells hc e g _ r
  intro m o
  exact s (promote g h) (Ident.raise o h) i j
#print axioms boundedContrast
end Contrast
