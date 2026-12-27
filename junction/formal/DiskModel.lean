import DiskHol
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {F G W : Plane R} {u : Nat → R}

theorem mult_off (h : ∀ i, i < n → ¬(u i = x ∧ y = 0)) :
    mult u x y n = 0 := by
  classical
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mult,if_neg (h n (by omega))]
    exact ih (fun i hi => h i (by omega))

theorem multAxis (u : Nat → R) (x y : R) (n : Nat) : mult u x y n = 0 ∨ y = 0 := by
  by_cases h : y=0
  · exact Or.inr h
  exact Or.inl (mult_off (by intros; grind))

theorem multBoundary (h : ∀ i, i < n → rad Z (u i) 0 < r^2)
    (e : rad Z x y = r^2) : mult u x y n = 0 := by
  apply mult_off
  intro i hi v
  have p := h i hi
  rw [v.1,←v.2,e] at p
  grind

def Interior (F : Plane R) (Z r : R) (u : Nat → R) (n : Nat) :=
  ∀ x y, rad Z x y < r^2 → Series F x y (mult u x y n)

theorem Interior.weight (l : Interior F Z r u n) (p : 0 < r)
    (band : ∀ i, i < n → rad Z (u i) 0 < r^2)
    (reg : Regular Z r W)
    (edge : ∀ x y, rad Z x y = r^2 → Near x y (Cont G))
    (id : ∀ x y, rad Z x y < r^2 → G x y = F x y * W x y) :
    Deflated Z r u n G := by
  apply LocalData.deflate p
  intro x y h
  by_cases k : rad Z x y = r^2
  · refine ⟨G,?_,fun v => False.elim (by grind)⟩
    apply (edge _ _ k).imp
    intro i j v
    exact ⟨v,by rw [multBoundary band k,Semiring.pow_zero]; grind⟩
  have sm : rad Z x y < r^2 := by grind
  obtain ⟨g,hg,jg⟩ := (l _ _ sm).localData (multAxis _ _ _ _)
  refine ⟨fun i j => g i j*W i j,?_,fun _ => jg.mul (reg.jet _ _ sm)⟩
  apply (hg.and ((radCont Z).upper sm)).imp
  intro i j q
  have t : rad Z i j ≤ r^2 := by grind
  exact ⟨q.1.1.mul (reg.cont _ _ t),by rw [id i j q.2,q.1.2,Semiring.mul_assoc]⟩

theorem Interior.deflate (l : Interior F Z r u n) (p : 0 < r)
    (band : ∀ i, i < n → rad Z (u i) 0 < r^2)
    (edge : ∀ x y, rad Z x y = r^2 → Near x y (Cont F)) :
    Deflated Z r u n F :=
  l.weight p band (Regular.const 1) edge (by intros; grind)

theorem Deflated.mul (l : Deflated Z r u n F) (t : Regular Z r W) :
    Deflated Z r u n (fun i j => F i j*W i j) := by
  obtain ⟨g,rg,e⟩ := l
  exact ⟨_,rg.mul t,fun i j h => by dsimp only; rw [e i j h,Semiring.mul_assoc]⟩

theorem largeBand (q : Count.Band u n a Z) (ha : 0 < a) :
    ∀ i, i < n → rad Z (u i) 0 < Z^2 := by
  intro i hi
  obtain ⟨l,k⟩ := q i hi
  have := mul_pos (show 0 < u i by grind) (show 0 < 2*Z-u i by grind)
  unfold rad; grind

theorem smallBand (q : Count.Band u n a Z) (d : Count.Disk Z a w v r) :
    ∀ i, i < n → rad Z (u i) 0 < r^2 := by
  intro i hi
  obtain ⟨l,k⟩ := q i hi
  have e := d.real l k
  have p := d.pos
  have := mul_pos (show 0 < Z by grind) (show 0 < u i by grind)
  unfold rad; grind

#print axioms Interior.weight

end DiskProof
