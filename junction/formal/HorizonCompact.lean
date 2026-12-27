import HorizonGrid
import HorizonMesh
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
open Bridge DiskProof Moments
namespace Horizon
variable [Euclidean R] {μ ω : Nat → R}

theorem truncate (h : Backdrop.Pool μ ω s K U) (t : R) : ∃ i, Trunc μ t i := by
  obtain ⟨n,a⟩ := h.escapes (t^2)
  induction n with
  | zero => exact ⟨0,by intro j w; omega,fun j l => lt_of_lt_of_le a (h.mono _ _ l)⟩
  | succ n ih =>
    by_cases b : t^2 < μ n
    · exact ih b
    refine ⟨n+1,?_,fun j l => lt_of_lt_of_le a (h.mono _ _ l)⟩
    intro j l
    exact le_trans (h.mono j n (by omega)) (by grind)


/-- Count the small poles directly on one segment. The zero-length
    branch has no contributing poles and uses zero residues above cutoff. -/
theorem compact (hc : CompleteUnit R) (hk : 1≤K) (h : 1024000*s=1)
    (p : Load L K ρ U) (short : L≤1) (ht : 0<t) :
    ∃ μ ω n, Backdrop.Pool μ ω s K U ∧ Bridge.Trunc μ (10*t) n ∧ (n:R)≤1+10*t*L := by
  rcases p.actual 1 zero_lt_one with ⟨z,_⟩|⟨g,q,_⟩
  · have g : Short.RI.Segment (fun _ => 1) 1 K :=
      ⟨hc,zero_lt_one,⟨regularC 1,fun _ _ => le_refl _⟩,fun _ _ => hk⟩
    let μ := fun i => g.poles i+1+100*t^2
    have a (i : Nat) : 0<μ i := by
      have := g.polesPos i; have := sq_nonneg (a:=t); unfold μ; grind
    have m (i j : Nat) (l : i≤j) : μ i≤μ j := by
      have := g.polesMono l; unfold μ; grind
    have e (B : R) : ∃ j,B<μ j := by
      obtain ⟨j,u⟩ := g.escape B
      exact ⟨j,by have := sq_nonneg (a:=t); unfold μ; grind⟩
    refine ⟨μ,_,0,emptyPool hc hk h p z a m e,⟨by intros; omega,?_⟩,by rw [z,Semiring.natCast_zero]; grind⟩
    intro j _; have := g.polesPos j; unfold μ; grind
  have w := actualPool hc hk h p q
  obtain ⟨n,c⟩ := truncate w (10*t)
  refine ⟨_,_,n,w,c,?_⟩
  have y : 0<10*t := by grind
  obtain ⟨j,m,v⟩ := stepCount hc (zero_lt_one (R:=R)) (mul_pos y g.len)
  rw [Semiring.mul_one] at m v
  have a : 0<j := by
    by_cases e : j=0
    · rw [e,Semiring.natCast_zero] at m
      have := mul_pos y g.len; grind
    omega
  obtain ⟨M,d,l⟩ := narrowLayout g short a n
  have b := narrowRank y g.len m (d.orthogonal.spectral c.low d.cover) l
  have := natCast_le_natCast_of_le (R:=R) _ _ b
  grind

#print axioms compact
end Horizon

end Prism
