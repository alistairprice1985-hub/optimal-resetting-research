import Upper
open Std Lean.Grind Lean.Grind.OrderedRing
namespace Upper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {n m : Nat} {p q dp dq : Fn R}

def Split (f : Fn R) := Bdd f ∧ ∃ u : Fn R, Bdd u ∧ ∀ t r, f t r = f 0 r + t*u t r

theorem freeze (hf : Bdd p) : Bdd (fun _ r => p 0 r) := by
  obtain ⟨B,h,u⟩ := hf
  exact ⟨B,h,fun _ r _ _ c d => u 0 r (by grind) zero_le_one c d⟩

theorem Split.mul (hp : Split p) (hq : Split q) : Split (fun t r => p t r*q t r) := by
  obtain ⟨bp,u,bu,eu⟩ := hp
  obtain ⟨bq,v,bv,ev⟩ := hq
  refine ⟨bp.mul bq,_,(bu.mul bq).add ((freeze bp).mul bv),?_⟩
  intro t r
  have x := eu t r
  have y := ev t r
  grind

theorem Split.sub (hp : Split p) (hq : Split q) : Split (fun t r => p t r-q t r) := by
  obtain ⟨bp,u,bu,eu⟩ := hp
  obtain ⟨bq,v,bv,ev⟩ := hq
  refine ⟨?_,_,bu.add bv.neg,?_⟩
  · simp only [Ring.sub_eq_add_neg]
    exact bp.add bq.neg
  · intro t r
    have x := eu t r
    have y := ev t r
    grind

theorem splitPoly (hp : Poly n p dp) : Split p ∧ Split dp := by
  induction hp with
  | zero =>
    have e : Split (fun (_ _ : R) => 0) := ⟨Bdd.const _,_,Bdd.const 0,by intros; grind⟩
    exact ⟨e,e⟩
  | step a b hb prev ih =>
    obtain ⟨⟨_,u,bu,eu⟩,⟨_,v,bv,ev⟩⟩ := ih
    have bp := bounded (Poly.step a b hb prev)
    refine ⟨⟨bp.1,_,hb.add (Bdd.rate.mul bu),?_⟩,⟨bp.2,_,bu.add (Bdd.rate.mul bv),?_⟩⟩
    · intro t r
      have := eu t r
      grind
    · intro t r
      have := eu t r
      have := ev t r
      grind

theorem order (hp : Poly n p dp) (nz : ∃ r, p 0 r ≠ 0) :
    ∃ k : Nat, k < n ∧ ∃ a : R, a ≠ 0 ∧ ∃ u v : Fn R, Bdd u ∧ Bdd v ∧
      ∀ r, p 0 r = r^k * (a+r*u 0 r) ∧
        r*dp 0 r = r^k * ((k : R)*a + r*v 0 r) := by
  induction hp with
  | zero => obtain ⟨r,h⟩ := nz; exact False.elim (h rfl)
  | @step n p dp a b hb prev ih =>
    by_cases h : a = 0
    · subst a
      obtain ⟨s,hs⟩ := nz
      have hn : p 0 s ≠ 0 := by intro e; apply hs; dsimp only; rw [e]; grind
      obtain ⟨k,hk,c,hc,u,v,hu,hv,e⟩ := ih ⟨s,hn⟩
      refine ⟨k+1, by omega,c,hc,u,_,hu,hu.add hv,?_⟩
      intro r
      obtain ⟨f,g⟩ := e r
      dsimp only
      rw [Semiring.pow_succ,Semiring.natCast_succ, f, g]
      grind
    · have bd := bounded prev
      refine ⟨0,by omega,a,h,p,_,bd.1,bd.1.add (Bdd.rate.mul bd.2),?_⟩
      intro r
      rw [Semiring.pow_zero, Semiring.natCast_zero]
      grind
end Upper
