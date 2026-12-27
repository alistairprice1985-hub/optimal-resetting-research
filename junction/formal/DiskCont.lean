import DiskCompact
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

abbrev Plane (R : Type) := R → R → R
variable {f g : Plane R}

def Cont (f : Plane R) (x y : R) :=
  ∀ ε, 0 < ε → Near x y (fun u v => Close (f x y) ε (f u v))

theorem Cont.lower (h : Cont f x y) (e : a < f x y) : Near x y (fun u v => a < f u v) :=
  (h (f x y-a) (by grind)).imp (fun u v k => by unfold Close at k; grind)

theorem Cont.upper (h : Cont f x y) (e : f x y < a) : Near x y (fun u v => f u v < a) :=
  (h (a-f x y) (by grind)).imp (fun u v k => by unfold Close at k; grind)

theorem Cont.const (a : R) : Cont (fun _ _ => a) x y :=
  fun _ he => Near.all (fun _ _ => center he a)

theorem Cont.real : Cont (fun a _ => a) x y :=
  fun ε he => ⟨ε,he,fun _ _ h _ => h⟩

theorem Cont.imag : Cont (fun _ b => b) x y :=
  fun ε he => ⟨ε,he,fun _ _ _ h => h⟩

theorem Cont.add (h : Cont f x y) (k : Cont g x y) :
    Cont (fun u v => f u v + g u v) x y := by
  intro e he
  obtain ⟨δ,p,q,_⟩ := smaller he he
  apply ((h δ p).and (k (e-δ) (by grind))).imp
  intro u v b
  unfold Close at *
  grind

theorem Cont.neg (h : Cont f x y) : Cont (fun u v => -f u v) x y := by
  intro e he
  apply (h e he).imp
  intro u v b
  unfold Close at *
  grind

theorem Cont.sub (h : Cont f x y) (k : Cont g x y) :
    Cont (fun u v => f u v - g u v) x y := by
  simp only [Ring.sub_eq_add_neg]
  exact h.add k.neg

theorem bound (a : R) : ∃ b, 0 < b ∧ -b < a ∧ a < b := by
  by_cases h : a < 0
  · exact ⟨1-a,by grind,by grind,by grind⟩
  exact ⟨1+a,by grind,by grind,by grind⟩

theorem scaleSmall (h : 0 < a) (he : 0 < e) :
    ∃ δ, 0 < δ ∧ ∀ u v, -a < u → u < a → -δ < v → v < δ → -e < u*v ∧ u*v < e := by
  obtain ⟨δ,p,q,_⟩ := smaller (mul_pos he (inv_pos_iff.mpr h)) he
  have t := (lt_mul_inv_iff_mul_lt _ _ h).mp q
  refine ⟨δ,p,?_⟩
  intro u v j k l m
  by_cases z : 0 ≤ v
  · have := mul_le_mul_of_nonneg_right (show -a ≤ u by grind) z
    have := mul_le_mul_of_nonneg_right (show u ≤ a by grind) z
    have := mul_lt_mul_of_pos_right m h
    grind
  have := mul_le_mul_of_nonpos_right (show -a ≤ u by grind) (show v ≤ 0 by grind)
  have := mul_le_mul_of_nonpos_right (show u ≤ a by grind) (show v ≤ 0 by grind)
  have := mul_lt_mul_of_pos_right l h
  grind

theorem Cont.mul (h : Cont f x y) (k : Cont g x y) :
    Cont (fun u v => f u v * g u v) x y := by
  intro e he
  obtain ⟨a,p,l,u⟩ := bound (f x y)
  obtain ⟨b,q,m,v⟩ := bound (g x y)
  obtain ⟨δ,pos,lδ,_⟩ := smaller he he
  obtain ⟨t,pt,r⟩ := scaleSmall p pos
  obtain ⟨s,ps,o⟩ := scaleSmall q (show 0 < e-δ by grind)
  apply ((((h.lower l).and (h.upper u)).and (k t pt)).and (h s ps)).imp
  intro i j z
  unfold Close at *
  have a1 := r (f i j) (g i j-g x y) z.1.1.1 z.1.1.2 (by grind) (by grind)
  have b1 := o (g x y) (f i j-f x y) m v (by grind) (by grind)
  grind

theorem Cont.sq (h : Cont f x y) : Cont (fun u v => (f u v)^2) x y := by
  have eq : (fun u v => (f u v)^2) = fun u v => f u v*f u v := by funext u v; grind
  rw [eq]; exact h.mul h

def rad (Z x y : R) := (x-Z)^2 + y^2

theorem radCont (Z : R) : Cont (rad Z) x y :=
  (Cont.real.sub (Cont.const Z)).sq.add Cont.imag.sq

#print axioms radCont

end DiskProof
