import BackdropSlow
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
variable {μ ω : Nat → R} {F G : Triple R}

def skip {X : Type} (f : Nat → X) (n : Nat) := fun i => f (n+i)

theorem Pool.sift (p : Pool μ ω s K U) (b : R) :
    ∃ n : Nat, (∀ i,i<n → μ i≤b) ∧ ∀ i,b≤skip μ n i := by
  obtain ⟨n,g⟩ := p.escapes b
  induction n with
  | zero => exact ⟨0,by intro i h; omega,fun i => le_trans (le_of_lt g) (p.mono _ _ (by omega))⟩
  | succ n ih =>
    by_cases q : b<μ n
    · exact ih q
    exact ⟨n+1,fun i l => le_trans (p.mono i n (by omega)) (by grind),
      fun i => le_trans (le_of_lt g) (p.mono _ _ (by omega))⟩

theorem Pool.strip (p : Pool μ ω s K U) (hs : 0≤s) (i : 0<t) (n : Nat) :
    Pole.value (skip μ n) (Pole.residues (skip ω n)) (real t)=
      real (K⁻¹*(U (K⁻¹*t)).v-chunk μ ω n 0 t) := by
  have v := p.res (u:=real t) (Or.inl i)
  have d := Pole.realTerms p.pos (le_of_lt i) ω
  rw [chunkZero]
  have e (n : Nat) : Summed (fun j => Pole.terms μ (Pole.residues ω) (real t) (n+j))
      (real (K⁻¹*(U (K⁻¹*t)).v-Moments.partialSum (Pole.freq μ ω t) n)) := by
    induction n with
    | zero =>
      simp only [Nat.zero_add,Moments.partialSum,show ∀ t : R,t-0=t by intros; grind,d]
      exact p.stopped hs i
    | succ n h =>
      have y := h.tail
      rw [show (fun j => Pole.terms μ (Pole.residues ω) (real t) (n+1+j))=
          (fun j => Pole.terms μ (Pole.residues ω) (real t) (n+(j+1))) by
            funext j; rw [show n+1+j=n+(j+1) by omega]]
      rw [d] at y ⊢
      rw [Moments.partialSum,show ∀ a b c : R, real (a-(b+c))=real (a-b)-real c by
        intros; apply Bridge.ext <;> simp <;> grind]
      exact y
  exact (v.drop n).sum1.unique (e n)

def reduced (μ ω : Nat → R) (K : R) (U : R → YLow.Jet R) (n : Nat) :=
  fun x => (⟨(U x).v-K*chunk μ ω n 0 (K*x),0,0⟩ : YLow.Jet R)

theorem Pool.rest (p : Pool μ ω s K U) (hs : 0≤s) (h : 0<K) (n : Nat) :
    Pool (skip μ n) (skip ω n) s K (reduced μ ω K U n) := by
  refine ⟨fun _ _ h => p.mono _ _ (by omega),?_,fun _ => p.pos _,fun _ => p.mid _,p.base.drop n,?_⟩
  · intro x
    obtain ⟨i,h⟩ := p.escapes x
    exact ⟨i,lt_of_lt_of_le h (p.mono _ _ (by omega))⟩
  intro t ht
  rw [p.strip hs ht]
  dsimp only [reduced]
  rw [←Semiring.mul_assoc,Field.mul_inv_cancel (show K≠0 by grind),Semiring.one_mul,
    show ∀ x y : R,K⁻¹*(x-y)=K⁻¹*x-K⁻¹*y by intros; grind,←Semiring.mul_assoc,Field.inv_mul_cancel (show K≠0 by grind)]
  grind
#print axioms Pool.strip
end Backdrop
end Prism
