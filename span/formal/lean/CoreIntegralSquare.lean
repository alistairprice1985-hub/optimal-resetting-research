import CoreIntegralHomogeneous
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A finite square system for the endpoint interpolant. -/
noncomputable section
open Set Real Polynomial Module
namespace BrownianSpan.Obstruction

abbrev Coeff (S : Finset ℝ) := ℝ × ↥(degreeLT ℝ (2*S.card-3))

abbrev inside (S : Finset ℝ) (a B : ℝ) := (S.erase a).erase B

def equations (S : Finset ℝ) (a B s : ℝ) :
    Coeff S →ₗ[ℝ] ((↥S → ℝ) × (↥(inside S a B) → ℝ)) where
  toFun y := (fun i => probe s y.1 y.2 i,
    fun i => probe s (s*y.1) ((y.2 : ℝ[X])-derivative (y.2 : ℝ[X])) i)
  map_add' y z := by
    apply Prod.ext <;> funext t <;>
      simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Submodule.coe_add,
        probe,source,eval_add,eval_sub,map_add] <;> ring
  map_smul' z y := by
    apply Prod.ext <;> funext t <;>
      simp only [RingHom.id_apply,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,
        Submodule.coe_smul,probe,source,eval_smul,eval_sub,derivative_smul,smul_eq_mul] <;> ring

variable {S : Finset ℝ} {a B s : ℝ}

theorem smallDegree (ab : a < B) (left : a ∈ S) (right : B ∈ S)
    (P : degreeLT ℝ (2*S.card-3)) : (P:ℝ[X]).natDegree < 2*S.card-3 := by
  have two : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨a,left,B,right,ab.ne⟩
  by_cases e : (P:ℝ[X]) = 0
  · rw [e,natDegree_zero]
    omega
  exact (natDegree_lt_iff_degree_lt e).mpr (mem_degreeLT.mp P.property)

theorem square (hs : s < 1) (ab : a < B) (left : a ∈ S) (right : B ∈ S) :
    Function.Bijective (equations S a B s) := by
  have inj : Function.Injective (equations S a B s) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    have v := congrArg Prod.fst hy
    have w := congrArg Prod.snd hy
    obtain ⟨b0,p0⟩ := homogeneous (b:=y.1) hs ab left right
      (smallDegree ab left right y.2)
      (fun t ht => congrFun v ⟨t,ht⟩)
      (fun t ht na nb => congrFun w ⟨t,Finset.mem_erase.mpr
        ⟨nb,Finset.mem_erase.mpr ⟨na,ht⟩⟩⟩)
    exact Prod.ext b0 (Subtype.ext p0)
  have two : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨a,left,B,right,ab.ne⟩
  have qi : (inside S a B).card = S.card-2 := by
    have hb := Finset.mem_erase.mpr ⟨ab.ne',right⟩
    unfold inside
    rw [Finset.card_erase_of_mem hb,Finset.card_erase_of_mem left]
    omega
  refine ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp inj⟩
  unfold Coeff
  rw [finrank_prod,finrank_prod,finrank_self,(degreeLTEquiv ℝ _).finrank_eq,
    finrank_pi,finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe,qi]
  omega

#print axioms square
end BrownianSpan.Obstruction
