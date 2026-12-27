import ContrastTriangle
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
theorem localUp (hc:CompleteUnit R) (p:Chain m) (l:0≤x) (z:m 1 x=0) (u:0<m 2 x) :
    ∃ d,0<d ∧ ∀y,0≤y → x-d<y → y<x+d → x≠y → m 0 x<m 0 y := by
  obtain ⟨d,j,h⟩ := closeD (p 2) l u
  have q (y:R) (a:0≤y) (b:x-d<y) (c:y<x+d) : 0<m 2 y := by
    have := (h _ a b c).1;grind
  refine ⟨d,j,?_⟩
  intro y a b c n
  by_cases g:x<y
  · apply (p 0).strict hc l g
    intro t i f
    have := (p 1).strict hc l i (by intro s e w;exact q s (by grind) (by grind) (by grind))
    grind
  have t := ((D.const 0).sub (p 0)).strict hc a (show y<x by grind) (by
    intro t i f
    have := (p 1).strict hc (le_of_lt (lt_of_le_of_lt a i)) f
      (by intro s e w;exact q s (by grind) (by grind) (by grind))
    grind)
  grind

theorem wellUp (hc:CompleteUnit R) (p:Chain m) (l:0≤x) (z:m 1 x=0) (u:0<m 2 x) :
    Well (m 0) x := by
  obtain ⟨d,j,h⟩ := localUp hc p l z u
  refine ⟨l,d,j,?_⟩
  intro y a b c
  by_cases g:x=y
  · rw [g];exact le_refl _
  exact le_of_lt (h _ a b c g)

theorem twoUp (hc:CompleteUnit R) (p:Chain m) (h:∀r,0≤r → m 1 r=0 → 0<m 2 r)
    (a:0≤x) (b:x<y) (u:m 1 x=0) (v:m 1 y=0) : False := by
  have c := le_trans a (le_of_lt b)
  obtain ⟨z,i,j,q⟩ := between hc (p 0) (wellUp hc p a u (h _ a u)) (wellUp hc p c v (h _ c v)) b
  obtain ⟨t,g,f,_⟩ := smaller (show 0<z-x by grind) (show 0<z-x by grind)
  have w := ((Moments.Der.const 0).sub (Prism.der (p 0))).interior
    (by grind : 0<x+t) (show x+t<z by grind) j (by
      intro r l m
      have := q _ (by grind : x≤r) m
      grind)
  have d : m 1 z=0 := by grind
  have k : 0≤z := by grind
  obtain ⟨δ,e,s⟩ := localUp hc p k d (h _ k d)
  obtain ⟨r,rp,r₁,r₂⟩ := smaller e (show 0<y-z by grind)
  have := s (z+r) (by grind) (by grind) (by grind) (by grind)
  have := q (z+r) (by grind) (by grind)
  grind

theorem upward (hc:CompleteUnit R) (p:Chain m) (h:∀r,0≤r → m 1 r=0 → 0<m 2 r) :
    ArmAbs.Report m 1 := by
  intro n t F z
  by_cases g:n≤1
  · exact g
  have a := (z.range 0 (by omega)).1
  have b := z.mono 0 1 (by omega) (by omega)
  have u : m 1 (F 0)=0 := z.vanish 0 0 (by omega) (by omega) rfl
  have v : m 1 (F 1)=0 := z.vanish 1 1 (by omega) (by omega) rfl
  by_cases e:F 0=F 1
  · have d : m 2 (F 0)=0 := z.vanish 0 1 (by omega) (by omega) e
    have := h _ a u;grind
  exact (twoUp hc p h a (by grind) u v).elim
end Contrast
