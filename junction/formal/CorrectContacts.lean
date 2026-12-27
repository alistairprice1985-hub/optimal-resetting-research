import CorrectExtension
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n K a b h σ y B C d g p r s t e u v H z D : R}
variable {J Z G T Y : R → Jet R} {l : Integral R n} {β : R → R}
variable {φ W X P : R → Jet R} {ν : R}
def bill (T G Y Z : R → Jet R) (B r : R) := (T r).v+num G Y B r/(Z r).v

def CoMin (f : R → R) (a b : R) :=
  0 ≤ a ∧ a<b ∧ f a=f b ∧ ∀ x, 0 ≤ x → f b ≤ f x

theorem CoMin.affine {f g : R → R} (m : CoMin f a b) {u v : R} (p : 0 < u)
    (id : ∀ r, 0 ≤ r → g r=u*f r+v) : CoMin g a b := by
  obtain ⟨i,j,k,o⟩ := m
  have y := le_trans i (le_of_lt j)
  refine ⟨i,j,?_,fun r l => ?_⟩
  · rw [id a i,id b y,k]
  rw [id b y,id r l]
  have := mul_le_mul_of_nonneg_left (o r l) (le_of_lt p)
  grind

theorem nz {u : R} (h : 0<u) : u ≠ 0 := by grind
theorem addpos {u v : R} (i : 0 ≤ u) (j : 0<v) : 0<u+v := by grind
theorem jump {u v w : R} (k : 0<v*w⁻¹) : u<u+v/w := by rw [Field.div_eq_mul_inv];grind
theorem cut {u v : R} (j : u<v) (p : 0<v) : 0<1-v⁻¹*u := by
  have k := Field.inv_mul_cancel (a:=v) (by grind)
  have := mul_lt_mul_of_pos_left j (inv_pos_iff.mpr p)
  grind

theorem contacts (hc : CompleteUnit R) (f : Physical T G Y P X W φ B b h p ν d D)
    (t : Curve T) (g : Curve G) (z : Curve Z) (zp : ∀ r, 0 ≤ r → 0 < (Z r).v)
    (t0 : (T 0).v=0) (m : CoMin (bill T G Y Z B) a b) :
    ∃ y J, Picture J Z T G Y a b y B := by
  have bl := le_trans m.1 (le_of_lt m.2.1)
  have gp (r : R) (l : 0 ≤ r) (_ : r ≤ b) : 0 ≤ (G r).v := by
    rw [f.pair r l]
    exact mul_nonneg (f.wf.signs r l).1 (f.arm.tail r l).nn
  have y1 : 1 ≤ (Y b).v := by
    rw [←f.y0]
    exact monotone hc f.yf.diff (le_refl _) bl
      (fun x l _ => (f.yf.signs x (le_of_lt l)).2.1)
  have np : 0 < num G Y B b := by
    exact addpos (mul_nonneg bl (gp b bl (le_refl _))) (mul_pos f.bp (lt_of_lt_of_le zero_lt_one y1))
  have k := mul_pos np (inv_pos_iff.mpr (zp b bl))
  have tm (x : R) (l : 0 ≤ x) (u : x ≤ b) : (T x).v ≤ (T b).v :=
    monotone hc t.diff l u (fun r j n => le_trans (le_of_lt f.dp)
      (f.consequences hc (le_trans l (le_of_lt j)) (le_of_lt n)).1)
  let M := bill T G Y Z B b
  have v : (T b).v < M := jump k
  have mp : 0 < M := lt_of_le_of_lt (t0 ▸ tm 0 (le_refl _) bl) v
  have up := inv_pos_iff.mpr mp
  have h0 := Field.inv_mul_cancel (a:=M) (nz mp)
  have rp (r : R) (l : 0 ≤ r) (u : r ≤ b) : 0 < den T M⁻¹ r :=
    cut (lt_of_le_of_lt (tm _ l u) v) mp
  obtain ⟨J,cv,l,e,w⟩ := quotient t g f.yf.toCurve bl rp B
  refine ⟨M⁻¹,J,up,f.bp,m.1,m.2.1,cv,z,t,g,f.yf.toCurve,t0,?_,f.y0,
    (f.yf.signs _ (le_refl _)).2.1,fun r l _ => (f.yf.signs r l).2.2,gp,zp,?_,?_,h0,l,e,w⟩
  · rw [f.pair _ (le_refl _)]
    simp only [times,f.w0,f.arm.mass,Semiring.mul_one]
  · intro r l
    have j := mul_le_mul_of_nonneg_left (m.2.2.2 r l) (le_of_lt up)
    exact le_trans (show 1 ≤ M⁻¹*M by rw [h0];exact le_refl _) j
  change M⁻¹*bill T G Y Z B a=1
  rw [m.2.2.1];exact h0
#print axioms contacts
end Correct
