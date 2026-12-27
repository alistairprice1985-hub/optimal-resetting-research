import BackdropPool
import MeshSelect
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

theorem emptyPool (hc : CompleteUnit R) (hk : 1≤K) (h : 1024000*s=1)
    (p : Load L K ρ U) (z : L=0) (a : ∀ i,0<μ i)
    (m : ∀ i j,i≤j → μ i≤μ j) (e : ∀ B,∃ j,B<μ j) :
    Backdrop.Pool μ (fun _ => 0) s K U := by
  have i := inv_pos_iff.mpr (show 0<K by grind)
  have b : 0≤s := by grind
  have d (t : R) (j : Nat) : Pole.freq μ (fun _ => 0) t j=0 := by
    unfold Pole.freq; grind
  refine ⟨m,e,a,fun j => by rw [d]; exact le_refl _,?_,?_⟩
  · refine ⟨hc,⟨s,by grind,?_⟩,0,?_⟩
    · intro j
      have := (coordinates (real (μ j)+real s)).1.2
      have := a j
      simp only [addRe,realRe] at *
      grind
    rw [Pole.realTerms a b]
    intro j
    exact (zeroSeries (v:=fun i => mag (real (Pole.freq μ (fun _ => 0) s i)))
      (by intro i; dsimp only; rw [d,magReal (le_refl _)])).1 j
  intro t l
  rcases p.actual _ (mul_pos i l) with ⟨_,u⟩|⟨y,_,_⟩
  · rw [u,show K⁻¹*(High.zeroJ R).v=0 by unfold High.zeroJ; dsimp; grind]
    exact Pole.realSum a (le_of_lt l) (fun j => by rw [d]; exact le_refl _) (zeroSeries (d _))
  have := y.len; grind

theorem actualPool (hc : CompleteUnit R) (hk : 1≤K) (h : 1024000*s=1)
    (p : Load L K ρ U) {g : Short.RI.Segment ρ L K} (q : Solver g) :
    Backdrop.Pool g.poles g.weight s K U := by
  have i := inv_pos_iff.mpr (show 0<K by grind)
  have b : 0≤s := by grind
  have m : ∀ i j,i≤j → g.poles i≤g.poles j := fun _ _ l => g.polesMono l
  refine ⟨m,g.escape,g.polesPos,g.termNN b,
    Pole.baseRegular hc b (q.mixture b) m,?_⟩
  intro t l
  rw [p.agrees q (mul_pos i l)]
  exact q.bridgeReal 0 (le_of_lt l)


theorem select (hc : CompleteUnit R) (hk : 1≤K) (h : 1024000*s=1)
    (p : Load L K ρ U) (l : Allowed L K k) (gap : ¬Mode L (K⁻¹*s) ρ) :
    ∃ μ ω, Backdrop.Pool μ ω s K U ∧ Cells.Cover μ k := by
  rcases p.actual 1 zero_lt_one with ⟨z,_⟩|⟨g,q,_⟩
  · have g : Short.RI.Segment (fun _ => 1) 1 K :=
      ⟨hc,zero_lt_one,⟨regularC 1,fun _ _ => le_refl _⟩,fun _ _ => hk⟩
    exact ⟨g.poles,_,emptyPool hc hk h p z g.polesPos (fun _ _ l => g.polesMono l)
      g.escape,unitCover g k⟩
  have y : ¬g.poles 0≤s := fun e => gap (g.firstMode e)
  exact ⟨_,_,actualPool hc hk h p q,g.spectralCover (by grind) l⟩

theorem partition (h : Cells.Cover μ k) (hc : CompleteUnit R)
    (ha : 12800≤A) (hd : 1+(k:R)≤D) (ht : 0<t) :
    ∃ n, Bridge.Trunc μ (10*t) n ∧ Count.Partition n (10*t) A D := by
  have d := h.discrete ha
  obtain ⟨n,a⟩ := d.trunc (10*t)
  refine ⟨n,a,?_⟩
  by_cases z : n=0
  · exact Or.inl z
  have l := d.threshold a (by omega) (by grind) (by grind)
  obtain ⟨N,size,split⟩ := h.cells
  obtain ⟨p,m,v⟩ := stepCount hc (zero_lt_one (R:=R)) (show 0<10*t*A by grind)
  have hp : 0<p := by
    by_cases q : p=0
    · rw [q,Semiring.natCast_zero] at m; grind
    omega
  obtain ⟨M,g⟩ := split p hp n
  refine Or.inr ⟨l,N,p,M,?_,by grind,by grind,g.orthogonal.spectral a.low g.cover,
    fun i k => (Cells.bigger (g.cover i k) (by grind) ha).cell (by grind)⟩
  have b := natCast_le_natCast_of_le (R:=R) _ _ size
  rw [Semiring.natCast_add,show ((16:Nat):R)=16 from Semiring.natCast_eq_ofNat 16] at b
  have := cast_nn (R:=R) k
  have := mul_le_mul_of_nonneg_right ha (show 0≤D by grind)
  grind

#print axioms select
#print axioms partition
end Horizon

end Prism
