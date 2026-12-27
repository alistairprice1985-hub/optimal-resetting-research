import JunctionLinkArm
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}
namespace JunctionLink
open Short
variable {τ : Nat → R} {F₀ X₀ X₁ X₂ : R → Jet R}
variable {Q₀ : R → R → Occ.Obs R → R}

/-- A well in the nonnegative rate axis has a closed one-sided
    neighborhood at the origin and a two-sided one elsewhere. -/
theorem closedWell (h : Well f x) : LocalMinimum f x := by
  obtain ⟨p,δ,i,w⟩ := h
  obtain ⟨a,v,l,_⟩ := smaller i i
  exact ⟨x-a,x+a,by grind,by grind,fun y hy lo hi => w y hy (by grind) (by grind)⟩

theorem openWell (hx : 0≤x) (h : LocalMinimum f x) : Well f x := by
  obtain ⟨a,b,l,r,q⟩ := h
  obtain ⟨t,pt,i,j⟩ := smaller (show 0<x-a by grind) (show 0<b-x by grind)
  exact ⟨hx,t,pt,fun y hy lo hi => q y hy (by grind) (by grind)⟩

/-- Maxima at a boundary of the gap are also attained inside it,
    by moving a small distance towards the other minimum. -/
theorem between (hc : CompleteUnit R) (h : Short.D f g)
    (u : Well f x) (v : Well f y) (l : x<y) :
    ∃ z,x<z ∧ z<y ∧ ∀ s,x≤s → s≤y → f s≤f z := by
  obtain ⟨t,a,b,q⟩ := ((D.const 0).sub h).minimum hc u.1 l
  have z (s : R) (i : x≤s) (j : s≤y) : f s≤f t := by
    have k := q _ i j
    try dsimp only at k
    grind
  by_cases i : x<t
  · by_cases j : t<y
    · exact ⟨t,i,j,z⟩
    have eq : t=y := by grind
    obtain ⟨_,δ,e,r⟩ := v
    obtain ⟨m,w,j₁,j₂⟩ := smaller e (show 0<y-x by grind)
    have k := r (y-m) (by have := u.1; grind) (by grind) (by grind)
    exact ⟨y-m,by grind,by grind,fun s a b => le_trans (z s a b) (by grind)⟩
  obtain ⟨hx,δ,e,r⟩ := u
  obtain ⟨m,w,j₁,j₂⟩ := smaller e (show 0<y-x by grind)
  have k := r (x+m) (by grind) (by grind) (by grind)
  exact ⟨x+m,by grind,by grind,fun s a b => le_trans (z s a b) (by grind)⟩

theorem crest (hc : CompleteUnit R) (h : Short.D f g) (d : Moments.Der f (fun x => -u x))
    (p : Well f x) (q : Well f y) (l : x<y) :
    ∃ z,x<z ∧ z<y ∧ u z=0 := by
  obtain ⟨z,i,j,w⟩ := between hc h p q l
  have := p.1
  obtain ⟨m,t,r,_⟩ := smaller (show 0<z-x by grind) (show 0<z-x by grind)
  have y := ((Moments.Der.const 0).sub d).interior
    (by grind : 0<x+m) (show x+m<z by grind) j (by
      intro a lo hi
      have := w _ (by grind : x≤a) hi
      grind)
  exact ⟨z,i,j,by grind⟩

#print axioms crest
end JunctionLink

end Prism
