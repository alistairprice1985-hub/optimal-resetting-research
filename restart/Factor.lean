import Contact
open Std Lean.Grind Lean.Grind.OrderedRing
namespace Upper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {n m : Nat} {p q dp dq : Fn R}

def W (p dp q dq : Fn R) (t r : R) := dp t r*q t r - p t r*dq t r

theorem separate (hq : Poly m q dq) :
    ∃ u : Fn R, Bdd u ∧ ∀ r, q 0 r = q 0 0 + r*u 0 r := by
  cases hq with
  | zero => exact ⟨_,Bdd.const 0,by intros; grind⟩
  | step x y h prev => exact ⟨_,(bounded prev).1,by intros; grind⟩

theorem factor (hp : Poly (n+1) p dp) (hq : Poly m q dq)
    (h0 : p 0 0 = 0) (nonzero : ∃ r, p 0 r ≠ 0) (den : q 0 0 ≠ 0) :
    ∃ k : Nat, k < n ∧ ∃ c : R, c ≠ 0 ∧ ∃ u : Fn R, Bdd u ∧
      ∀ r, W p dp q dq 0 r = r^k * (c + r*u 0 r) := by
  cases hp with
  | @step n' p dp x y h prev =>
    have hx : x = 0 := by grind
    subst x
    obtain ⟨s,hs⟩ := nonzero
    have hn : p 0 s ≠ 0 := by intro e; apply hs; dsimp only; rw [e]; grind
    obtain ⟨k,hk,a,ha,u,v,hu,hv,e⟩ := order prev ⟨s,hn⟩
    obtain ⟨w,hw,j⟩ := separate hq
    obtain ⟨bq,bd⟩ := bounded hq
    have ka : (k : R)+1 ≠ 0 := by
      have : (0:R) ≤ (k:R) := by
        generalize k = z; induction z with
        | zero => rw [Semiring.natCast_zero]; grind
        | succ k ih => rw [Semiring.natCast_succ]; have := zero_lt_one (R:=R); grind
      have := zero_lt_one (R:=R)
      grind
    let c := ((k:R)+1)*a
    have hne : c*q 0 0 ≠ 0 := by unfold c; grind
    have bu := (((hu.add hv).mul bq).add ((Bdd.const c).mul hw)).add
      ((((Bdd.const a).add (Bdd.rate.mul hu)).mul bd).neg)
    refine ⟨k,hk,c*q 0 0,hne,_,bu,?_⟩
    intro r
    unfold W
    dsimp only
    obtain ⟨f,g⟩ := e r
    rw [f,g]
    have hq0 := j r
    unfold c
    grind

theorem decompose (hp : Poly (n+1) p dp) (hq : Poly m q dq)
    (h0 : p 0 0 = 0) (nonzero : ∃ r, p 0 r ≠ 0) (den : q 0 0 ≠ 0) :
    ∃ k : Nat, k < n ∧ ∃ c : R, 0 < c ∧ ∃ u v : Fn R, Bdd u ∧ Bdd v ∧
      ∀ t r, W p dp q dq t r = 0 → r^k * (c+r*u t r) = t*v t r := by
  obtain ⟨k,hk,c,hc,u,hu,h⟩ := factor hp hq h0 nonzero den
  obtain ⟨ap,bp⟩ := splitPoly hp
  obtain ⟨aq,bq⟩ := splitPoly hq
  have sw : Split (W p dp q dq) := (bp.mul aq).sub (ap.mul bq)
  obtain ⟨_,v,hv,e⟩ := sw
  by_cases hc' : 0 < c
  · refine ⟨k,hk,c,hc',_,_,freeze hu,hv.neg,?_⟩
    intro t r hz
    have a := e t r
    rw [hz,h] at a
    grind
  · refine ⟨k,hk,-c,by grind,_,_,(freeze hu).neg,hv,?_⟩
    intro t r hz
    have a := e t r
    rw [hz,h] at a
    grind
end Upper
