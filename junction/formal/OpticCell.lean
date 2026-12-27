import OpticDensity
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
def dist (a r t : R) := (t-1)*(2*a*(1+r)*(1+t*r))⁻¹
def dens (a r t : R) := t⁻¹*(a*(1+t*r)*(1+t*r))
theorem cellBounds (p : Forward a s) (i : -1≤512*r) (j : 512*r≤1)
    (m : -1≤512*(t*r)) (n : 512*(t*r)≤1) (l : 1≤t) :
    t-1≤8*dist a r t ∧ dist a r t≤t-1 ∧
    1≤2*t*dens a r t ∧ t*dens a r t≤4 := by
  obtain ⟨u,v⟩ := p.area i j m n
  have z : 0<2*a*(1+r)*(1+t*r) := by grind
  have e : dist a r t*(2*a*(1+r)*(1+t*r))=t-1 := by
    rw [dist,Semiring.mul_assoc,Field.inv_mul_cancel (by intro hh;rw [hh] at z;grind),Semiring.mul_one]
  have f : t*dens a r t=a*(1+t*r)*(1+t*r) := by
    rw [dens,←Semiring.mul_assoc,Field.mul_inv_cancel (by grind),Semiring.one_mul]
  obtain ⟨u',v'⟩ := p.area m n m n
  have h := mul_le_mul_of_nonneg_left u (show 0≤t-1 by grind)
  have k := mul_le_mul_of_nonneg_left v (show 0≤t-1 by grind)
  refine ⟨?_,?_,by grind,by grind⟩
  · apply (mul_le_mul_iff_of_pos_right z).mp
    rw [Semiring.mul_assoc (a:=(8:R)),e];grind
  apply (mul_le_mul_iff_of_pos_right z).mp
  rw [e];grind

namespace Stage
variable {f : Stage R}
def span (f : Stage R) (n : Nat) (y t : R) : Nat → R → R
  | 0,_ => 0
  | k+1,a => dist (f.advance n y a) (y*f.next.rate n y) t +
              t*f.next.span n y t k (f.advance n y a)
def finish (f : Stage R) (n : Nat) (y : R) : Nat → R → R
  | 0,a => a*(1+f.rate n y)*(1+f.rate n y)
  | k+1,a => y*f.next.finish n y k (f.advance n y a)
theorem Good.cell (p : f.Good n) (i : 0≤y) (j : y≤1) (m : Forward a (f.budget n))
    (l : 1≤t) (h : t*y≤1) :
    let A := f.advance n y a
    let q := y*f.next.rate n y
    t-1≤8*dist A q t ∧ dist A q t≤t-1 ∧ 1≤2*t*dens A q t ∧ t*dens A q t≤4 := by
  have b := p.step.mixCap i j i j
  have d := p.step.mixCap i j (mul_nonneg (show 0≤t by grind) i) h
  rw [Semiring.mul_assoc] at d
  exact cellBounds (p.push i j m) b.1 b.2 d.1 d.2 l

theorem Good.spanBounds (p : f.Good n) (i : 0≤y) (j : y≤1) (m : Forward a (f.budget n))
    (l : 1≤t) (h : t*y=1) (k : Nat) :
    t^k-1≤8*f.span n y t k a ∧ f.span n y t k a≤t^k-1 := by
  induction k generalizing f a with
  | zero => rw [span,Semiring.pow_zero];grind
  | succ k ih =>
    obtain ⟨b,d⟩ := ih p.step (p.push i j m)
    have tn : 0≤t := by grind
    have u := mul_le_mul_of_nonneg_left b tn
    have v := mul_le_mul_of_nonneg_left d tn
    have e := p.cell i j m l (by rw [h];exact le_refl _)
    rw [span,Semiring.pow_succ];grind

theorem Good.endBounds (p : f.Good n) (i : 0≤y) (j : y≤1) (m : Forward a (f.budget n)) (k : Nat) :
    y^k≤2*f.finish n y k a ∧ f.finish n y k a≤4*y^k := by
  induction k generalizing f a with
  | zero =>
    obtain ⟨u,v⟩ := p.rateCap i j
    have := m.area u v u v
    rw [finish,Semiring.pow_zero];grind
  | succ k ih =>
    obtain ⟨b,d⟩ := ih p.step (p.push i j m)
    have u := mul_le_mul_of_nonneg_left b i
    have v := mul_le_mul_of_nonneg_left d i
    rw [finish,Semiring.pow_succ];grind
end Stage
#print axioms Stage.Good.spanBounds
#print axioms Stage.Good.endBounds
end Optical
