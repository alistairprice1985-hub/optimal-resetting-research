import VariationFinal
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace Variation
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y z r s t u w q : R} {n k i j : Nat}
variable {a c b v l : Nat→R} {A C B f g h : R→R} {X Y Z E m : Nat→R→R}

theorem Series.flat (p : Series a c b X Y) (h : Data a c b v A C B f)
    (e : v i=v (i+1)) : osc X Y i 0=0 := by
  have k := (p.den (i+1)).low (r:=0) (le_refl _)
  have d := lt_of_lt_of_le (iterate h.bp (i+1) 0) k
  rw [osc,p.origin h (i+1),p.origin h i,e,Semiring.mul_assoc (v (i+1)) (Y (i+1) 0),
    Field.mul_inv_cancel (by grind)]
  grind

theorem interior (s : Smooth X Y) (hc : CompleteUnit R)
    (z : osc X Y 0 0=0) (l : 0<x) (h : osc X Y 0 x=0) :
    ∃ y,0<y ∧ y<x ∧ osc X Y 1 y=0 := by
  obtain ⟨y,i,j,k⟩ := (s.rate 0).rolle hc (le_refl _) l (z.trans h.symm)
  have t := s.grow 0 (le_of_lt i)
  change gain Y 0 y*osc X Y 1 y=0 at k
  have d := congrArg (fun z=>(gain Y 0 y)⁻¹*z) k
  have := Field.inv_mul_cancel (show gain Y 0 y≠0 by grind)
  exact ⟨y,i,j,by grind⟩

theorem Model.originBound (p : Model X Y m) (hc : CompleteUnit R) (q : Cross X Y 1)
    (r : Roots (Stationary m) n t l) (z : osc X Y 0 0=0) : n≤1 := by
  by_cases a : n≤1
  · exact a
  have i := (r.range 0 (by omega)).1
  have j := (r.range 1 (by omega)).1
  have e := r.mono 0 1 (by omega) (by omega)
  have f : m 1 (l 0)=0 := r.zero (i:=0) (by omega)
  have g : m 1 (l 1)=0 := r.zero (i:=1) (by omega)
  have w := p.first i f
  obtain ⟨y,u,v,h⟩ := interior p.smooth hc z i w
  have x := q.later y _ u v (by rw [h];exact le_refl _)
  by_cases b : l 0=l 1
  · have k : m 2 (l 0)=0 := r.vanish 0 1 (by omega) (by omega) b
    have := p.second i f k
    grind
  have := (roots p.smooth hc q i (show l 0<l 1 by grind) w (p.first j g)).1
  grind

theorem Series.force (p : Series a c b X Y) (o : Data a c b v A C B f)
    (e : v 1=v 2) (hx : 0<x) : 0<osc X Y 2 x := by
  have h : v 2<v 3 := o.pattern 1 (by omega) (by rw [e];exact le_refl _)
  have up (k : Nat) (l : 2≤k) : v k<v (k+1) := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases a : k=1
      · rw [a];exact h
      exact o.pattern k (by omega) (le_of_lt (ih (by omega)))
  have j := p.tilted o 2 (t:=1) (by
    intro a b i g
    rw [Semiring.one_mul,Semiring.one_mul]
    exact mono up i g) (by rw [Semiring.one_mul,Semiring.one_mul];exact h) hx
  rw [Semiring.one_mul] at j
  exact j

/-- The order contributed by zero is the number of initial equalities
of successive coefficient ratios. The supplied list itself is positive. -/
theorem Data.countWithOrigin (h : Data a c b v A C B f) (hc : CompleteUnit R)
    (lad : ∀ n,Ladder m n) (eq : ∀ x,0<x → f x=m 0 x)
    (r : Roots (Stationary m) n t l) (z : ∀ i,i<k → v i=v (i+1)) :
    n+k≤2 := by
  have a := h.count hc lad eq r
  by_cases i : k=0
  · omega
  obtain ⟨X,Y,p⟩ := source hc h
  have u := p.smooth h hc
  have j : Model X Y m := ⟨u,lad,fun _ hx=>by rw [p.base h hx,eq _ hx]⟩
  have l₀ := p.flat h (z 0 (by omega))
  have b := j.originBound hc (p.cross h hc) r l₀
  by_cases e : k=1
  · omega
  have w : v 1=v 2 := z 1 (by omega)
  have lt : v 2<v 3 := h.pattern 1 (by omega) (by rw [w];exact le_refl _)
  have s : k≤2 := by
    by_cases y : 2<k
    · have : v 2=v 3 := z _ y
      grind
    omega
  by_cases d : n=0
  · omega
  have k₀ := p.flat h (i:=1) w
  have x := (r.range 0 (by omega)).1
  obtain ⟨y,hy,_,q⟩ := interior u hc l₀ x (j.first x (r.zero (i:=0) (by omega)))
  have := u.positive hc 1 (le_refl _) hy (fun _ l _ =>p.force h w l)
  grind
#print axioms Data.countWithOrigin
end Variation
