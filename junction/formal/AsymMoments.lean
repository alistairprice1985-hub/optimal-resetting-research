import AsymWitness
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Asym
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {w : Point R} {z : Params R} {H : R}
variable {y q h : R}
theorem shortSecond (a : Witness w H z) (s : ShortData z h) : h ≤ z.m*z.L*z.p := by
  obtain ⟨Z,e,b⟩ := s
  apply second e
  intro x hx
  obtain ⟨u,v,w⟩ := b x hx
  rw [w]
  exact ⟨mul_nonneg (le_of_lt a.m) v.nonnegative,mul_le_mul_of_nonneg_left v.leRight (le_of_lt a.m)⟩

namespace Tail
variable (s : LongData z y q h) (e : Witness w H z) (i : Inside z.Y y)
include s e i

theorem outside (x : R) (u : Inside 1 x) :
    0 ≤ s.Z x ∧ s.Z x ≤ 1+z.d*(y+z.t) := by
  obtain ⟨a,b,p,r,w⟩ := s.formula x u
  have := mul_nonneg (le_of_lt e.dpos) r.nonnegative
  have := mul_le_mul_of_nonneg_left r.leRight (le_of_lt e.dpos)
  have := p.nonnegative
  have := p.leRight
  grind

theorem inside (x : R) (u : band z y x) :
    z.d*y ≤ s.Z x ∧ s.Z x ≤ z.n*(y+z.t) := by
  obtain ⟨l,r⟩ := u
  have := i.1
  have := i.2
  have := e.fits
  obtain ⟨a,b,p,v,w⟩ := s.formula x ⟨by grind,by grind⟩
  have := mul_le_mul_of_nonneg_left (v.lower l) (le_of_lt e.dpos)
  have := mul_le_mul_of_nonneg_left v.leRight (le_of_lt e.dpos)
  have := p.nonnegative
  have := p.leLeft
  rw [e.n]
  grind

theorem firstBounds : z.d*z.d*y/z.n ≤ q ∧
    q ≤ z.n*(y+z.t)+1/z.n := by
  obtain ⟨a,b⟩ := momentBounds s.unit (outside s e i)
  obtain ⟨c,d⟩ := momentBounds s.heavy (inside s e i)
  have l := mul_le_mul_of_nonneg_left c (le_of_lt e.dpos)
  have u := mul_le_mul_of_nonneg_left d (le_of_lt e.dpos)
  have t := s.first
  have w := e.n
  have n := e.npos
  have inv := Field.inv_mul_cancel (show z.n ≠ 0 by grind)
  constructor
  · rw [Field.div_eq_mul_inv]
    apply (mul_le_mul_iff_of_pos_right n).mp
    rw [Semiring.mul_assoc,inv]
    grind
  · rw [Field.div_eq_mul_inv]
    apply (mul_le_mul_iff_of_pos_left n).mp
    have := mul_nonneg (show 0 ≤ y+z.t by have := i.1; have := e.t; grind) (show (0:R) ≤ 1 by grind)
    have := congrArg (· * (z.n*(y+z.t))) e.n
    have := congrArg (· * (y+z.t)) e.n
    grind

theorem variance : h-q^2 ≤ uv z := by
  have d := le_of_lt e.dpos
  have lo := i.1
  have hi := i.2
  have f := e.fits
  have t := e.t
  have dy := mul_nonneg d lo
  have dt := mul_nonneg d (le_of_lt t)
  have di := mul_le_mul_of_nonneg_left hi d
  have bg : s.a2-2*(z.d*y)*s.a+(z.d*y)^2 ≤ (z.d*(z.Y+z.t)+1)^2 := by
    apply centered s.unit
    intro x hx
    obtain ⟨l,r⟩ := outside s e i x hx
    grind
  have bd : s.b2-2*(z.d*y)*s.b+(z.d*y)^2 ≤ (z.d*z.t+1)^2 := by
    apply centered s.heavy
    intro x hx
    obtain ⟨l,r⟩ := inside s e i x hx
    rw [e.n] at r
    grind
  have b := mul_le_mul_of_nonneg_left bd d
  have u := mul_nonneg (le_of_lt e.npos) (sq_nonneg (a:=q-z.d*y))
  have v := sq_nonneg (a:=z.d*z.t+1)
  let G := (z.d*(z.Y+z.t)+1)^2
  let B := (z.d*z.t+1)^2
  let X := z.d*y
  have total : z.n*(h-q^2) + z.n*(q-X)^2 =
      (s.a2-2*X*s.a+X^2) + z.d*(s.b2-2*X*s.b+X^2) := by
    calc
      _ = z.n*h - 2*X*(z.n*q) + z.n*X^2 := by grind
      _ = _ := by rw [s.first,s.second,e.n]; grind
  have bound : z.n*(h-q^2) ≤ G + z.d*B := by
    change 0 ≤ z.n*(q-X)^2 at u
    change s.a2-2*X*s.a+X^2 ≤ G at bg
    change z.d*(s.b2-2*X*s.b+X^2) ≤ z.d*B at b
    grind -ring
  have eq : z.n * uv z = B + z.d*B + G := by
    change z.n * (B + G/z.n) = _
    have v : z.n*(G/z.n) = G := by
      rw [Field.div_eq_mul_inv,show z.n*(G*z.n⁻¹) = G*(z.n*z.n⁻¹) by grind,
        Field.mul_inv_cancel (show z.n ≠ 0 by have := e.npos; grind)]
      grind
    rw [show z.n*(B+G/z.n)=z.n*B+z.n*(G/z.n) by grind,v,e.n]
    grind
  apply (mul_le_mul_iff_of_pos_left e.npos).mp
  rw [eq]
  change 0 ≤ B at v
  have mono : ∀ A C B : R, 0 ≤ B → A+C ≤ B+C+A := by intros; grind
  exact le_trans bound (mono G (z.d*B) B v)
end Tail

end Asym
