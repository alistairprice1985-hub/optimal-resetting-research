import BandUniform
import BandSpace
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist Cr Short.Vol
namespace Band
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y a b c L : R}

theorem identical (hc : CompleteUnit R) {f g : R → R} (hf : BV L f) (hg : BV L g)
    (e : ∀ x, Short.Vol.Inside L x → f x=g x) (hl : 0 ≤ L) : I f L=I g L :=
  le_antisymm (Ieq hc hf hg (fun x hx => by rw [e x hx]; exact le_refl _) _ (endpoint hl))
    (Ieq hc hg hf (fun x hx => by rw [e x hx]; exact le_refl _) _ (endpoint hl))

theorem mom1 (hc : CompleteUnit R) (h : Coexist.Inside 1 x) :
    I (fun t => (clip t).val) x=(1/2)*(x*x) := by
  have b : BV x (fun t => (clip t).val) := by
    apply BV.mono
    intro a b l ab u
    rw [clipEq ⟨l,le_trans ab (le_trans u h.2)⟩,clipEq ⟨le_trans l ab,le_trans u h.2⟩]
    exact ab
  rw [identical hc b (powersBV x 1) (by
    intro t ht
    rw [clipEq ⟨ht.1,le_trans ht.2 h.2⟩]
    unfold mono
    rw [Semiring.pow_succ,Semiring.pow_zero]
    grind) h.1]
  have := integralPower hc 1 x (endpoint h.1)
  have cf : ((1+1:Nat):R)=2 := by simp only [Semiring.natCast_succ,Semiring.natCast_zero]; grind
  rw [cf] at this
  have half : (2:R)*(1/2)=1 := by rw [Field.div_eq_mul_inv,Semiring.one_mul,Field.mul_inv_cancel (by grind)]
  unfold mono at *
  have := congrArg (fun v => v*(x*x)) half
  grind

theorem mom2 (hc : CompleteUnit R) :
    I (fun t : R => (clip t).val*(clip t).val) 1=1/3 := by
  have b : BV 1 (fun t : R => (clip t).val) := unitMono hc (f:=fun t => t.val) (fun _ _ l => l)
  rw [identical hc (show BV 1 (fun t => (clip t).val*(clip t).val) from b.mul b)
    (powersBV 1 2) (by
      intro t ht
      rw [clipEq ht]
      unfold mono
      grind) zero_le_one]
  have := integralPower hc (R:=R) 2 1 (endpoint zero_le_one)
  have cf : ((2+1:Nat):R)=3 := by simp only [Semiring.natCast_succ,Semiring.natCast_zero]; grind
  rw [cf] at this
  have third : (3:R)*(1/3)=1 := by rw [Field.div_eq_mul_inv,Semiring.one_mul,Field.mul_inv_cancel (by grind)]
  unfold mono at *
  rw [Semiring.one_pow] at this
  grind

theorem uniform (hc : CompleteUnit R) : ∃ v : Uniform (unitLaw hc), ∀ t, v.U t=t.val := by
  have m (x : UnitR R) : (unitLaw hc).ok (fun t => low x.val t.val) :=
    unitMono hc (fun _ _ h => lowInc (le_refl _) h)
  refine ⟨⟨fun t => t.val,fun t => t.property,unitMono hc (fun _ _ h => h),?_,mom2 hc,m,?_⟩,fun _ => rfl⟩
  · have := mom1 hc (endpoint (zero_le_one (R:=R)))
    rw [Semiring.one_mul,Semiring.mul_one] at this
    exact this
  intro t
  let f := fun x => low t.val (clip x).val
  have b : BV 1 f := m t
  obtain ⟨F,p⟩ := b
  have q : BV t.val f := ⟨F,fun _ _ l h u => p _ _ l h (le_trans u t.property.2)⟩
  have c : BV 1 (fun x : R => (clip x).val) := unitMono hc (f:=fun t => t.val) (fun _ _ h => h)
  obtain ⟨G,d⟩ := c
  have v := identical hc q (show BV t.val (fun x => (clip x).val) from
    ⟨G,fun _ _ l h u => d _ _ l h (le_trans u t.property.2)⟩) (by
      intro x hx
      unfold f
      rw [clipEq ⟨hx.1,le_trans hx.2 t.property.2⟩]
      unfold low
      have := hx.2
      split <;> grind) t.property.1
  have k := interval (s:=t.val) (t:=t.val) (p.integral hc t.property)
    (p.integral hc (endpoint zero_le_one)) t.property.1 t.property.2 (by
      intro y i j
      unfold f
      rw [clipEq ⟨le_trans t.property.1 i,j⟩]
      unfold low
      split <;> grind)
  rw [v,mom1 hc t.property] at k
  have h : (2:R)*(1/2)=1 := by rw [Field.div_eq_mul_inv,Semiring.one_mul,Field.mul_inv_cancel (by grind)]
  have := congrArg (fun v => v*(t.val*t.val)) h
  have eq := le_antisymm k.2 k.1
  change I f 1=t.val-1/2*(t.val*t.val)
  dsimp only at this
  grind

#print axioms uniform
end Band
