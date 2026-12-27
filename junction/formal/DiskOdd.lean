import DiskReflect
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {U V P Q : Plane R}

/-- A function represented by U+iV on a disk about zero. The
    complex chart P+iQ at the center is the first divided difference. -/
structure Chart0 (r : R) (U V P Q : Plane R) : Prop where
  cont : ∀ x y, rad 0 x y ≤ r^2 → Cont U x y ∧ Cont V x y
  hol : ∀ x y, rad 0 x y < r^2 → Hol U V x y
  tail : Hol P Q 0 0
  limit : Cont P 0 0 ∧ Cont Q 0 0
  step : Near 0 0 (fun i j =>
    U i j = U 0 0 + i*P i j - j*Q i j ∧
    V i j = V 0 0 + i*Q i j + j*P i j)

def delta (U V : Plane R) := norm (odd U) (odd V)
def gain (P Q : Plane R) := norm (even P) (even Q)

theorem Chart0.delta_reg (h : Chart0 r U V P Q) : Regular 0 r (delta U V) := by
  apply Regular.norm
  · intro x y p
    have q := h.cont x y p
    have u := h.cont (-x) (-y) (by rw [mirrorRad]; exact p)
    exact ⟨q.1.add u.1.mirror.neg,q.2.add u.2.mirror.neg⟩
  intro x y p
  have q := h.hol x y p
  have u := h.hol (-x) (-y) (by rw [mirrorRad]; exact p)
  exact q.add u.mirror.neg

theorem Chart0.near (h : Chart0 r U V P Q) :
    Near 0 0 (fun i j => delta U V i j = rad 0 i j * gain P Q i j) := by
  have aux : Near (-(0:R)) (-0) (fun i j =>
    U i j = U 0 0 + i*P i j - j*Q i j ∧
    V i j = V 0 0 + i*Q i j + j*P i j) := by
    rw [show -(0:R)=0 by grind]
    exact h.step
  apply (h.step.and aux.mirror).imp
  intro i j b
  have f : odd U i j = i*even P i j-j*even Q i j := by
    unfold odd even mirror; rw [b.1.1,b.2.1]; grind
  have g : odd V i j = i*even Q i j+j*even P i j := by
    unfold odd even mirror; rw [b.1.2,b.2.2]; grind
  unfold delta gain norm rad
  rw [f,g]
  grind

open Classical in
noncomputable def ratio (U V P Q : Plane R) : Plane R :=
  fun i j => if 0 < rad 0 i j then delta U V i j*(rad 0 i j)⁻¹ else gain P Q i j

theorem ratioPos (l : 0 < rad 0 x y) :
    Near x y (fun i j => delta U V i j*(rad 0 i j)⁻¹ = ratio U V P Q i j) := by
  apply ((radCont 0).lower l).imp
  intro i j a; rw [ratio,if_pos a]

theorem Chart0.ratio_reg (h : Chart0 r U V P Q) : Regular 0 r (ratio U V P Q) := by
  have l : Near 0 0 (fun i j => gain P Q i j = ratio U V P Q i j) := by
    apply h.near.imp
    intro i j t
    rw [ratio]
    split
    · rename_i b
      rw [t,CommSemiring.mul_comm (rad 0 i j),Semiring.mul_assoc,Field.mul_inv_cancel (by grind)]
      grind
    rfl
  have ng : -(0:R)=0 := by grind
  have trivial : ∀ i j : R, ¬0 < rad 0 i j → i=0 ∧ j=0 := by
    intro i j p
    by_cases q : (0:R)=i ∧ j=0
    · grind
    exact False.elim (p (radPos q))
  constructor
  · intro i j e
    by_cases p : 0 < rad 0 i j
    · exact ((h.delta_reg.cont i j e).mul ((radCont 0).inv p)).localEq (ratioPos p)
    obtain ⟨rfl,rfl⟩ := trivial i j p
    obtain ⟨a,b⟩ := h.limit
    have m : Cont P (-0) (-0) := by rw [ng]; exact a
    have n : Cont Q (-0) (-0) := by rw [ng]; exact b
    exact ((a.add m.mirror).sq.add (b.add n.mirror).sq).localEq l
  intro i j e
  by_cases p : 0 < rad 0 i j
  · exact ((h.delta_reg.jet i j e).mul (((regularRad 0 r 0).jet i j e).inv p)).localEq (ratioPos p)
  obtain ⟨rfl,rfl⟩ := trivial i j p
  have m : Hol P Q (-0) (-0) := by rw [ng]; exact h.tail
  exact (h.tail.add m.mirror).jet.localEq l

#print axioms Chart0.ratio_reg

end DiskProof
