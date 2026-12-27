import BackdropTriple
import BackdropWindow
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable [Euclidean R] {L : R} {ρ : R → R} {U V : R → YLow.Jet R}

open Short.Taylor
namespace Backdrop
variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R} {T T₁ T₂ : R → High.Block R}
variable {φ φ₁ φ₂ : R → R} {P : R → YLow.Jet R}
variable {α β : Nat → R} {f g h : Map R} {u v' q q' : C R} {W H : R}
open Witness (Size J2)

variable {μ ω : Nat → R}

structure Channel (μ ω : Nat → R) (s K : R) (U : R → YLow.Jet R) : Prop where
  mono : ∀ i j,i≤j → μ i≤μ j
  escapes : ∀ b,∃ i,b<μ i
  low : ∀ i,32*s≤μ i
  pos : ∀ i,0<μ i
  mid : ∀ i,0≤Pole.freq μ ω s i
  base : Pole.Regular μ (Pole.residues ω) (real s)
  axis : ∀ t,0<t → Pole.value μ (Pole.residues ω) (real t)=real (K⁻¹*(U (K⁻¹*t)).v)

theorem channel (hc : CompleteUnit R) (hk : 1≤K) (h : 1024000*s=1)
    (p : Load L K ρ U) (x : ¬Mode L (K⁻¹*(32*s)) ρ) : ∃ μ ω,Channel μ ω s K U := by
  have a : 0<K := by grind
  have b : 0≤s := by grind
  have i := inv_pos_iff.mpr a
  rcases p.actual 1 zero_lt_one with ⟨z,_⟩|⟨g,q,_⟩
  · have g : Short.RI.Segment (fun _ => 1) 1 K :=
      ⟨hc,zero_lt_one,⟨regularC 1,fun _ _ => le_refl _⟩,fun _ _ => hk⟩
    let n := fun i => g.poles i+1
    have nn (j : Nat) : 0<n j := by have := g.polesPos j; unfold n; grind
    have d (t : R) (j : Nat) : Pole.freq n (fun _ => 0) t j=0 := by
      unfold Pole.freq; grind
    refine ⟨n,fun _ => 0,fun i j l => by have := g.polesMono l; unfold n; grind,?_,
      fun j => by have := g.polesPos j; unfold n; grind,nn,fun j => by rw [d]; exact le_refl _,?_,?_⟩
    · intro B; obtain ⟨j,h⟩ := g.escape B; exact ⟨j,by unfold n; grind⟩
    · refine ⟨hc,⟨1,zero_lt_one,?_⟩,0,?_⟩
      · intro j
        have := (coordinates (real (n j)+real s)).1.2
        have := g.polesPos j
        simp only [addRe,realRe,n] at *
        grind
      rw [Pole.realTerms nn b]
      intro j
      exact (zeroSeries (v:=fun i => mag (real (Pole.freq n (fun _ => 0) s i)))
        (by intro i; dsimp only; rw [d,magReal (le_refl _)])).1 j
    intro t l
    rcases p.actual _ (mul_pos i l) with ⟨_,e⟩|⟨y,_,_⟩
    · rw [e,show K⁻¹*(High.zeroJ R).v=0 by unfold High.zeroJ; dsimp; grind]
      exact Pole.realSum nn (le_of_lt l) (fun j => by rw [d]; exact le_refl _) (zeroSeries (d _))
    have := y.len; grind
  have m : ∀ i j,i≤j → g.poles i≤g.poles j := fun _ _ l => g.polesMono l
  refine ⟨g.poles,g.weight,m,g.escape,?_,g.polesPos,g.termNN b,
    Pole.baseRegular hc b (q.mixture b) m,?_⟩
  · intro j
    have y := m 0 j (by omega)
    by_cases f : g.poles 0≤32*s
    · exact False.elim (x (g.firstMode f))
    grind
  intro t l
  rw [p.agrees q (mul_pos i l)]
  exact q.bridgeReal 0 (le_of_lt l)

theorem Channel.regular (p : Channel μ ω s K U) (l : ∀ i,0<mag (real (μ i)+u)) :
    Pole.Regular μ (Pole.residues ω) u := by
  obtain ⟨_,h⟩ := Pole.gapAway p.pos p.mono p.escapes l
  exact p.base.transfer h

theorem Channel.onWindow (p : Channel μ ω s K U) (h : Window t s A u) :
    Pole.Regular μ (Pole.residues ω) u := by
  apply p.regular
  intro i
  have v := h.factor (μ i) (p.low i)
  have := h.ref; have := p.pos i; have := magNN (real (μ i)+u)
  by_cases b : mag (real (μ i)+u)=0
  · rw [b] at v; grind
  grind
#print axioms channel
end Backdrop
end Prism
