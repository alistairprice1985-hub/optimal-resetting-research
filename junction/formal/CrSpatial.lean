import CrString
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist
namespace Cr
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {E : Type} {Y r m p h u : R}
variable {T : Type} {y : R} {z : Params R}

namespace StringData
variable (a : StringData R T E Y m)

noncomputable def Z (y x : R) := m*a.law.I (fun t => low x (a.X y t))
noncomputable def moment (y : R) := a.law.I (fun t => a.Z y (a.X y t))
noncomputable def higher (y : R) := a.law.I (fun t => a.Z y (a.X y t)*a.Z y (a.X y t))

theorem zval (i : Inside Y y) :
    a.val ((a.A y).G a.one) = fun t => a.Z y (a.X y t) := by
  funext t
  rw [a.kernel y i]
  simp only [a.unit,Semiring.mul_one,Z]

theorem zok (i : Inside Y y) : a.law.ok (fun t => a.Z y (a.X y t)) := by
  rw [←a.zval i]
  exact a.ok _

theorem first (i : Inside Y y) : a.arc.d1 y = m*a.moment y := by
  change a.B a.one ((a.A y).G a.one) = _
  rw [a.inner,a.zval i]
  simp only [a.unit,Semiring.one_mul,moment]

theorem second (i : Inside Y y) : a.arc.d2 y = m*a.higher y := by
  change a.B ((a.A y).G a.one) ((a.A y).G a.one) = _
  rw [a.inner,a.zval i]; rfl

theorem value (i : Inside Y y) (j : 0 ≤ r) :
    a.arc.series.atR y r = m*a.law.I (a.val (a.f y r)) := by
  rw [a.arc.value i j]
  change a.B (a.f y r) a.one = _
  rw [a.inner]
  simp only [a.unit,Semiring.mul_one]

theorem coeff (i : Inside Y y) :
    a.arc.series.v y = m ∧ a.arc.series.d y = -m*a.moment y ∧
      a.arc.series.sec y 0 = m*a.higher y := by
  refine ⟨rfl,?_,(a.arc.second i).trans (a.second i)⟩
  change -a.arc.d1 y = _
  rw [a.first i]
  grind

theorem nonnegative (i : Inside Y y) : 0 ≤ a.moment y := by
  have p := (a.arc.bound y a.one a.one 1 1 i a.arc.unit a.arc.unit).1
  change 0 ≤ a.arc.d1 y at p
  rw [a.first i] at p
  apply (mul_le_mul_iff_of_pos_left a.pos).mp
  grind

theorem spectral (i : Inside Y y) (j : 0 ≤ r) :
    Stieltjes m (a.moment y) r (a.arc.series.atR y r) :=
  a.arc.test i j (a.first i) (a.nonnegative i)
end StringData

/-- Normalized two-component mixture over fixed labels.
The component variable can, for instance, be uniform on a unit interval. -/
structure Split (s : StringData R (Bool × T) E Y m) (a b : R) where
  law : Law T R (fun _ => True)
  restrict : ∀ f, s.law.ok f → ∀ i, law.ok (fun t => f (i,t))
  parts : ∀ f, s.law.ok f → m*s.law.I f =
    a*law.I (fun t => f (false,t))+b*law.I (fun t => f (true,t))

structure Long (s : StringData R (Bool × T) E z.Y z.n) extends Split s 1 z.d where
  segment : ∀ y, Inside z.Y y → ∀ t, band z y (s.X y (true,t))

namespace Long
variable {s : StringData R (Bool × T) E z.Y z.n} (l : Long (z:=z) s)

noncomputable def data (i : Inside z.Y y) : LongData z y (s.moment y) (s.higher y) := by
  let X := s.X y
  let Z := s.Z y
  have k := s.zok i
  refine ⟨Z,?_,l.law.I (fun t => Z (X (false,t))),l.law.I (fun t => Z (X (true,t))),
      l.law.I (fun t => Z (X (false,t))*Z (X (false,t))),
      l.law.I (fun t => Z (X (true,t))*Z (X (true,t))),?_,?_,?_,?_⟩
  · intro x hx
    have reg := s.okK y i x hx
    have u := minAvg l.law (fun t => X (false,t)) (a:=0) (b:=1) hx.1
      (fun t _ => ⟨(s.xpos y i _).1,s.xpos y i _⟩) (l.restrict _ reg false)
    have v := minAvg l.law (fun t => X (true,t)) (a:=y) (b:=y+z.t) hx.1
      (fun t _ => ⟨(s.xpos y i _).1,l.segment y i _⟩) (l.restrict _ reg true)
    refine ⟨_,_,u,v,?_⟩
    simpa only [Semiring.one_mul] using l.parts _ reg
  · exact l.law.moments (fun t => X (false,t)) Z (l.restrict _ k false)
      (fun t _ => s.xpos y i (false,t))
  · exact l.law.moments (fun t => X (true,t)) Z (l.restrict _ k true)
      (fun t _ => l.segment y i t)
  · simpa only [Semiring.one_mul] using l.parts _ k
  · simpa only [Semiring.one_mul] using l.parts _ (s.law.mul _ _ k k)
end Long
#print axioms Long.data
end Cr
