import ArborAtoms
import BridgeEnergy
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
namespace Arbor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

open High Moments

theorem sumPair {f : Nat → R} (p : 0≤f 0) (q : 0≤f 1)
    (r : ∀ i, f (i+2)=0) (u : f 0+f 1=a) : High.Sum f a := by
  have z : ∀ i, partialSum f (i+2)=a := by
    intro i
    induction i with
    | zero => change 0+f 0+f 1=a; grind
    | succ i ih =>
      change partialSum f (i+2)+f (i+2)=a
      rw [ih,r,Semiring.add_zero]
  constructor
  · intro n
    cases n with
    | zero => rw [partialSum]; grind
    | succ n =>
      cases n with
      | zero => change 0+f 0≤a; grind
      | succ n => rw [z n]; exact le_refl _
  intro b l
  rw [←z 0]; exact l _

theorem pole (p : 0<x) (e : s*x<1) :
    ∃ μ, 0<μ ∧ (μ+s)⁻¹=x := by
  have k := Field.inv_mul_cancel (show x≠0 by grind)
  refine ⟨x⁻¹-s,(mul_lt_mul_iff_of_pos_right p).mp (by grind),?_⟩
  rw [show x⁻¹-s+s=x⁻¹ by grind]
  have := Field.inv_mul_cancel (show x⁻¹≠0 by grind)
  have := congrArg (fun y => (x⁻¹)⁻¹*y) k
  grind

theorem Weights.mixture (h : Weights s a b c) {u : YLow.Jet R}
    (v : u.v=a) (l : -u.d=b) (r : u.dd=2*c) : Bridge.Admittance s u := by
  obtain ⟨x,y,A,B,p,q,t,z,k,m,j,d,w⟩ := h.data
  obtain ⟨μ,e,i⟩ := pole p t
  obtain ⟨ν,f,n⟩ := pole q z
  let poles : Nat → R := fun i => if i=0 then μ else ν
  let masses : Nat → R := fun i => if i=0 then A else if i=1 then B else 0
  refine ⟨poles,masses,?_,?_,?_,?_,c,r,?_⟩
  · intro i; unfold poles; split <;> assumption
  · intro i; unfold masses; split; exact k
    split; exact m
    exact le_refl _
  · exact sumPair (f:=masses) k m (fun i => by simp [masses]) (j.trans v.symm)
  · apply sumPair
    · change 0≤A*(μ+s)⁻¹; rw [i]; exact mul_nonneg k (le_of_lt p)
    · change 0≤B*(ν+s)⁻¹; rw [n]; exact mul_nonneg m (le_of_lt q)
    · intro i; simp [masses,Semiring.zero_mul]
    change A*(μ+s)⁻¹+B*(ν+s)⁻¹= -u.d
    rw [i,n,d,l]
  apply sumPair
  · exact mul_nonneg k (sq_nonneg (a:=(μ+s)⁻¹))
  · exact mul_nonneg m (sq_nonneg (a:=(ν+s)⁻¹))
  · intro i; simp [masses,Semiring.zero_mul]
  change A*((μ+s)⁻¹)^2+B*((ν+s)⁻¹)^2=c
  rw [i,n,w]

#print axioms Weights.mixture

end Arbor
