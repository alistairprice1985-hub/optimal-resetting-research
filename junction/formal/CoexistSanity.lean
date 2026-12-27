import CoexistPole
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Coexist
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

namespace Pole
/- Nonvacuity test for the interfaces. This is an auxiliary rational model,
   not the physical two-band diffusion. -/
variable {z : Params R} {y : R}

noncomputable def cut (x y : R) : R := by classical exact if x ≤ y then x else y

theorem cut_self (x : R) : cut x x = x := by unfold cut; split <;> rfl

theorem cut_spec {x l r : R} (hx : 0 ≤ x) (i : l ≤ y) (j : y ≤ r) (g : 0 ≤ y) :
    MinAvg l r x (cut x y) := by
  unfold cut; split <;> constructor <;> grind

theorem shortLift (h : Cert z) (cap : z.p ≤ z.m*z.L) : ShortData z (z.p^2) := by
  let t := z.p/z.m
  have k : z.m*t = z.p := by
    unfold t
    rw [Field.div_eq_mul_inv]
    have := congrArg (z.p * ·) (Field.mul_inv_cancel (show z.m ≠ 0 by have := h.m; grind))
    grind
  have a : 0 ≤ t := by
    apply (mul_le_mul_iff_of_pos_left h.m).mp
    have := spPos h
    grind
  have b : t ≤ z.L := (mul_le_mul_iff_of_pos_left h.m).mp (by rw [k]; exact cap)
  refine ⟨fun x => z.m*cut x t,?_,fun x i => ⟨_,cut_spec i.1 a b a,rfl⟩⟩
  intro A B C u
  have v := u t ⟨a,b⟩
  simp only [cut_self,k] at v
  exact v

noncomputable def longLift (h : Cert z) (i : Inside z.Y y) : LongData z y (z.n*y) ((z.n*y)^2) := by
  have yp := i.1
  have yn : y ≤ 1 := by have := i.2; have := h.fits; have := h.t; grind
  have yt : y ≤ y+z.t := by have := h.t; grind
  refine ⟨fun x => z.n*cut x y,?_,z.n*y,z.n*y,(z.n*y)^2,(z.n*y)^2,?_,?_,?_,?_⟩
  · intro x hx
    refine ⟨_,_,cut_spec hx.1 yp yn yp,cut_spec hx.1 (le_refl y) yt yp,?_⟩
    rw [h.n]; grind
  · intro A B C u
    have v := u y ⟨yp,yn⟩
    simp only [cut_self] at v
    exact v
  · intro A B C u
    have v := u y ⟨le_refl _,yt⟩
    simp only [cut_self] at v
    exact v
  · rw [h.n]; grind
  · rw [h.n]; grind

noncomputable def testModel (h : Cert z) (cap : z.p ≤ z.m*z.L) : Model z := by
  have qnn (y : R) (hy : Inside z.Y y) := mul_nonneg (le_of_lt h.npos) hy.1
  have pn := le_of_lt (spPos h)
  refine {
    P := path (1/2) (1/24) (1/720)
    S := path 1 (1/6) (1/120)
    W := path 1 (1/12) 0
    U := arm z.m (fun _ => z.p)
    V := arm z.n (fun y => z.n*y)
    pg := pathGood _ _ _
    sg := pathGood _ _ _
    wg := pathGood _ _ _
    ug := good z.m (Cont.const _) (fun _ _ => pn)
    vg := good z.n ((Cont.const z.n).mul Cont.position) qnn
    h := z.p^2
    q := fun y => z.n*y
    v := fun y => (z.n*y)^2
    short := shortLift h cap
    long := fun _ i => longLift h i
    path := fun y _ r _ => ⟨pathLow _ _ _ (le_of_lt (frac (by grind))) y r,
        pathLow _ _ _ (le_of_lt (frac (by grind))) y r,pathLow _ _ _ (le_refl _) y r⟩
    su := fun y _ _ hr => spectral (p:=fun _ => z.p) (y:=y) h.m pn hr
    sv := fun y i _ hr => spectral (p:=fun y => z.n*y) (y:=y) h.npos (qnn _ i) hr
    p0 := fun _ _ => ⟨rfl,rfl,rfl⟩
    s0 := fun _ _ => ⟨rfl,rfl,rfl⟩
    w0 := fun _ _ => ⟨rfl,rfl⟩
    u0 := fun y _ => ⟨rfl,rfl,sec z.m (fun _ => z.p) y⟩
    v0 := fun y _ => ⟨rfl,rfl,sec z.n (fun y => z.n*y) y⟩ }

open Sample
theorem sanity (hc : CompleteUnit R) :
    ∃ d : Model (Sample.data R), Coexistence (Sample.data R).Y d.total.atR := by
  have cap : Q.val R Sample.p < Q.val R (Sample.M * Sample.L) := by apply Q.lt; decide +kernel
  rw [Q.mul] at cap
  exact ⟨testModel Sample.exampleCert (le_of_lt cap),coexist hc Sample.exampleCert _⟩

#print axioms sanity
end Pole
end Coexist
