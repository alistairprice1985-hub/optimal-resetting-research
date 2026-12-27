import TowerLink
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Moments
namespace Tower
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
def Links (E : Nat → R → R) (n : Nat) :=
  ∀ i, i<n → Nonempty (Link (E i) (E (i+1)))

variable {E : Nat → R → R} {n : Nat} {δ : R} {τ : Nat → R}

theorem linksRolle (hc : CompleteUnit R) (h : Links E n) : Rolle E (n+1) δ := by
  intro i z x y p l _ ex ey
  obtain ⟨u⟩ := h i (by omega)
  exact u.rolle hc p l ex ey

def Box (B t : R) := -B≤t ∧ t≤B

theorem sweep (hc : CompleteUnit R) (h : Links E n) (r : Roots E (n+1) δ τ) :
    ∃ x:R, 0<x ∧ x≤δ ∧ E n x=0 ∧
    ∀ u B:R, δ≤u → 0≤B → (∀ v, x≤v → v≤u → Box B (E n v)) →
    Box (B*u^n) (fac n*E 0 u) := by
  induction n generalizing E δ τ with
  | zero =>
    obtain ⟨p,l⟩ := r.range 0 (by omega)
    refine ⟨τ 0,p,l,r.zero (by omega),?_⟩
    intro u B d _ z
    have a := z u (le_trans l d) (le_refl _)
    unfold Box at *
    rw [fac];grind
  | succ n ih =>
    let t := τ (n+1)
    obtain ⟨p,l⟩ := r.range (n+1) (by omega)
    have m : Roots E (n+1+1) t τ := ⟨fun i j => ⟨(r.range i j).1,
      r.mono i (n+1) (by omega) (by omega)⟩,r.mono,r.vanish⟩
    obtain ⟨y,w,_⟩ := descend m (linksRolle hc h) (by omega)
    have b : Links (fun j => E (j+1)) n := fun i a => h (i+1) (by omega)
    obtain ⟨x,xp,xt,z,a⟩ := ih b w
    refine ⟨x,xp,le_trans xt l,z,?_⟩
    intro u B du bn v
    have q : ∀ s,t≤s → s≤u → Box (B*s^n) (fac n*E 1 s) :=
      fun s ts su => a s B ts bn (fun c xc cs => v c xc (le_trans cs su))
    have j : E 0 t=0 := r.zero (by omega)
    obtain ⟨g⟩ := h 0 (by omega)
    have pos : 0<t := p
    have le : t≤u := le_trans l du
    have i := g.compare hc pos le j bn (fun s ts su => (q s ts su).2)
    have k := g.minus.compare (n:=n) hc pos le (by rw [j];grind) bn
      (fun s ts su => by have := (q s ts su).1;grind)
    exact ⟨by grind,i⟩
#print axioms sweep
end Tower
