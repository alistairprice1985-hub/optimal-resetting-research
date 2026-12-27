import FixChain
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w δ A : R} {j i n m k : Nat}

/-- Distinct, increasing witnesses with arbitrary finite cardinality. -/
theorem chooseOrdered (h : x<y) (k : Nat) :
    ∃ qs : List R,qs.length=k ∧ qs.Pairwise (· < ·) ∧ qs.Nodup ∧
      ∀ r∈qs,x<r ∧ r<y := by
  induction k generalizing x with
  | zero => exact ⟨[],rfl,.nil,.nil,by simp⟩
  | succ k ih =>
    obtain ⟨d,u,v,_⟩ := smaller (show 0<y-x by grind) (zero_lt_one (R:=R))
    obtain ⟨qs,l,a,b,c⟩ := ih (x:=x+d) (by grind)
    refine ⟨(x+d)::qs,by rw [List.length_cons,l],List.pairwise_cons.mpr ⟨fun r i => (c r i).1,a⟩,
      List.nodup_cons.mpr ⟨?_,b⟩,?_⟩
    · intro i;have := c _ i;grind
    intro r i
    rcases List.mem_cons.mp i with j|j
    · grind
    have := c r j;grind

theorem chooseDistinct (h : x<y) (k : Nat) :
    ∃ qs : List R,qs.length=k ∧ qs.Nodup ∧ ∀ r∈qs,x<r ∧ r<y := by
  obtain ⟨qs,l,_,a,b⟩ := chooseOrdered h k
  exact ⟨qs,l,a,b⟩

variable [Euclidean R] {S : R → Prop} {qs : List R} {τ : Nat → R} {f : R → R}

/-- The i-th pair records exactly the i-th entry, including multiplicity. -/
def PairedList (f : R → R) (qs : List R) (τ : Nat → R) :=
  ∀ i,∀ h : i<qs.length, f (τ (2*i))=qs[i] ∧ τ (2*i)=τ (2*i+1)

theorem PairedList.pairs (p : PairedList f qs τ) :
    Contact.Pairs τ (2*qs.length) :=
  ⟨_,rfl,fun i h => (p i h).2⟩

theorem PairedList.image (p : PairedList f qs τ) (r : R) :
    r∈qs ↔ ∃ i,i<2*qs.length ∧ r=f (τ i) := by
  constructor
  · intro h
    obtain ⟨i,j,e⟩ := List.mem_iff_getElem.mp h
    exact ⟨2*i,by omega,(e.symm.trans (p i j).1.symm)⟩
  rintro ⟨i,j,rfl⟩
  have l : i/2<qs.length := by omega
  obtain ⟨u,v⟩ := p (i/2) l
  have t : τ i=τ (2*(i/2)) := by
    rcases (show i=2*(i/2) ∨ i=2*(i/2)+1 by omega) with a|a
    · exact congrArg τ a
    exact (congrArg τ a).trans v.symm
  rw [t,u]
  exact List.getElem_mem l

theorem pairedNodes (o : 0≤δ) (a : 4*δ*(↑(2*qs.length):R)≤1)
    (y : ∀ r∈qs,∃ z,S z ∧ norm z≤δ ∧ f z=r) :
    ∃ τ, Nodes S δ τ (2*qs.length) ∧ PairedList f qs τ := by
  classical
  have v (j : Nat) (l : j<qs.length) := y _ (List.getElem_mem l)
  let entry (j : Nat) := if l : j<qs.length then Classical.choose (v j l) else 0
  have u (j : Nat) (l : j<qs.length) : S (entry j) ∧ norm (entry j)≤δ ∧ f (entry j)=qs[j] := by
    unfold entry;rw [dif_pos l];exact Classical.choose_spec (v j l)
  refine ⟨fun i => entry (i/2),⟨o,a,?_⟩,?_⟩
  · intro j l
    exact ⟨(u (j/2) (by omega)).1,(u (j/2) (by omega)).2.1⟩
  intro j l
  dsimp only
  rw [show 2*j/2=j by omega,show (2*j+1)/2=j by omega]
  exact ⟨(u j l).2.2,rfl⟩
#print axioms chooseDistinct
#print axioms pairedNodes
end Optical.Taper
