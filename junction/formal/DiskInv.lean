import DiskJet
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {f : Plane R} {g : R → R}

theorem Cont.inv (h : Cont f x y) (p : 0 < f x y) :
    Cont (fun i j => (f i j)⁻¹) x y := by
  intro δ k
  have e := Field.inv_mul_cancel (a:=f x y) (by grind)
  have b := mul_pos k p
  have lo := ((Cont.const ((f x y)⁻¹-δ)).mul h).upper (show ((f x y)⁻¹-δ)*f x y < 1 by grind)
  have hi := ((Cont.const ((f x y)⁻¹+δ)).mul h).lower (show 1 < ((f x y)⁻¹+δ)*f x y by grind)
  apply ((lo.and hi).and (h.lower p)).imp
  intro i j w
  have z := Field.inv_mul_cancel (a:=f i j) (by grind)
  exact ⟨(mul_lt_mul_iff_of_pos_right w.2).mp (by grind),
    (mul_lt_mul_iff_of_pos_right w.2).mp (by grind)⟩

theorem Taylor.lower (h : Taylor g a b) (p : c < g 0) :
    ∃ d, 0 < d ∧ ∀ t, -d < t → t < d → c < g t := by
  obtain ⟨l,k,u,bu,e⟩ := h
  obtain ⟨t,q,cmp⟩ := keepsign (show 0 < g 0-c by grind) (t:=(0:R)) (le_refl _) zero_le_one
    ((Bdd.const a).add (Bdd.rate.mul ((Bdd.const b).add (Bdd.rate.mul bu))))
  obtain ⟨δ,pδ,s,r⟩ := smaller k q
  refine ⟨δ,pδ,?_⟩
  intro w m n
  have v := cmp w (by grind) (by grind)
  rw [e _ (by grind) (by grind)]
  grind

open Classical in
theorem boundedInv (g : R → R) (p : 0 < c) :
    ∃ u : Fn R, Bdd u ∧ ∀ t, c < g t → u 0 t = (g t)⁻¹ := by
  let u := fun (_ t : R) => if c < g t then (g t)⁻¹ else 0
  have cp := inv_pos_iff.mpr p
  refine ⟨u,⟨c⁻¹,cp,?_⟩,fun t h => if_pos h⟩
  intro s t _ _ _ _
  unfold u
  split
  · rename_i k
    have pt : 0 < g t := by grind
    have := inv_pos_iff.mpr pt
    have := mul_lt_mul_of_pos_left k cp
    have := Field.inv_mul_cancel (a:=c) (by grind)
    have := Field.inv_mul_cancel (a:=g t) (by grind)
    exact ⟨by grind,(mul_le_mul_iff_of_pos_right pt).mp (by grind)⟩
  grind

theorem Taylor.invAux (h : Taylor g a b) (p : 0 < g 0)
    (l : a*(g 0)⁻¹+g 0*c=0) (m : b*(g 0)⁻¹+a*c+g 0*d=0) :
    Taylor (fun t => (g t)⁻¹) c d := by
  let T := fun t => (g 0)⁻¹+t*(c+t*d)
  have t0 : T 0 = (g 0)⁻¹ := by unfold T; grind
  have tt : Taylor T c d := Taylor.exact (by intro t; rw [t0])
  obtain ⟨δ,k,u,hu,prod⟩ := (h.mul tt).eq
    (show a*T 0+g 0*c = 0 by rw [t0,l]) (show b*T 0+a*c+g 0*d=0 by rw [t0,m])
  obtain ⟨q,z,f,_⟩ := smaller p p
  obtain ⟨e,o,lo⟩ := h.lower f
  obtain ⟨w,hw,eq⟩ := boundedInv g z
  obtain ⟨r,pr,s,v⟩ := smaller k o
  refine ⟨r,pr,_,(hu.mul hw).neg,?_⟩
  intro t ht it
  have gt := lo t (by grind) (by grind)
  have j := prod t (by grind) (by grind)
  dsimp only at j ⊢
  rw [t0,Field.mul_inv_cancel (a:=g 0) (by grind)] at j
  rw [eq _ gt]
  have u1 := Field.mul_inv_cancel (a:=g t) (by grind)
  have j1 := congrArg (fun y => y*(g t)⁻¹) j
  dsimp only at j1
  rw [show g t*T t*(g t)⁻¹ = T t by grind] at j1
  unfold T at j1
  grind

theorem Taylor.inv (h : Taylor g a b) (p : 0 < g 0) :
    Taylor (fun t => (g t)⁻¹) (-a*((g 0)⁻¹)^2)
      (a^2*((g 0)⁻¹)^3-b*((g 0)⁻¹)^2) := by
  have := Field.inv_mul_cancel (a:=g 0) (by grind)
  exact h.invAux p (by grind) (by grind)

#print axioms Taylor.inv

end DiskProof
