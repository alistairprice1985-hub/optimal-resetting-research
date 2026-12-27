import ContrastUnit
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

open ArmAbs
structure Triangle (m:Nat → R → R) (x y z u v w:R) : Prop where
  xp : 0≤x
  xu : x≤u
  uy : u≤y
  yv : y≤v
  vz : v≤z
  uw : u≤w
  wv : w≤v
  zb : z≤384
  hx : m 1 x=0
  hy : m 1 y=0
  hz : m 1 z=0
  hu : m 2 u=0
  hv : m 2 v=0
  hw : m 3 w=0

theorem gap (hc:CompleteUnit R) (d:D f g) (p:0≤x) (q:x≤y)
    (a:f x=0) (b:f y=0) (j:x=y → g x=0) :
    ∃ u,x≤u ∧ u≤y ∧ (x<y → x<u ∧ u<y) ∧ g u=0 := by
  by_cases h:x=y
  · exact ⟨x,le_refl _,q,by grind,j h⟩
  obtain ⟨u,l,r,s⟩ := d.rolle hc p (by grind : x<y) (by grind)
  exact ⟨u,by grind⟩

theorem failure (hc:CompleteUnit R) (s:Chain m) (h:¬ArmAbs.Report m 2)
    (bound:∀ r,0≤r → m 1 r=0 → r≤384) : ∃ x y z u v w,Triangle m x y z u v w := by
  have f : ∃ n t F,Ground (Stationary m) n t F ∧ 2<n := by
    apply Classical.byContradiction
    intro d;apply h;intro n t F q
    exact Nat.le_of_not_lt (fun l=>d ⟨_,_,_,q,l⟩)
  obtain ⟨n,t,F,z,k⟩ := f
  have r (i:Nat) (l:i<n) : m 1 (F i)=0 := by
    have e := z.vanish i i (le_refl _) l rfl
    rw [Nat.sub_self] at e;exact e
  have a := r 0 (by omega);have b := r 1 (by omega);have c := r 2 k
  have d := z.mono 0 1 (by omega) (by omega)
  have j := z.mono 1 2 (by omega) k
  have p := (z.range 0 (by omega)).1
  obtain ⟨u,u₁,u₂,u₃,u₄⟩ := gap hc (s 1) p d a b (z.vanish 0 1 (by omega) (by omega))
  obtain ⟨v,v₁,v₂,v₃,v₄⟩ := gap hc (s 1) (le_trans p d) j b c (z.vanish 1 2 (by omega) k)
  obtain ⟨w,w₁,w₂,_,w₄⟩ := gap hc (s 2) (le_trans p u₁) (le_trans u₂ v₁) u₄ v₄
    (by intro e;rw [show u=F 0 by grind];exact z.vanish 0 2 (by omega) k (by grind))
  exact ⟨_,_,_,_,_,_,p,u₁,u₂,v₁,v₂,w₁,w₂,bound _ (by grind) c,a,b,c,u₄,v₄,w₄⟩

theorem Triangle.fail (h:Triangle m x y z u v w) : ¬ArmAbs.Report m 2 := by
  intro q
  obtain ⟨a,b,c,d,e,j,k,l,o,p,s,t,g,r⟩ := h
  let F := fun i:Nat=>if i=0 then x else if i=1 then y else z
  have z₀ : Ground (Stationary m) 3 384 F := by
    refine ⟨?_,?_,?_⟩
    · intro i v;unfold F;split <;> grind
    · intro i j v q;unfold F;grind
    intro i j v q
    have i₀ : i=0 ∨ i=1 ∨ i=2 := by omega
    have j₀ : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases i₀ with rfl|rfl|rfl <;> rcases j₀ with rfl|rfl|rfl <;>
      simp [F,Stationary] <;> grind
  have := q z₀;omega
end Contrast
