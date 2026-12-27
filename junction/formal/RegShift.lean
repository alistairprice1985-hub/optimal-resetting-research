import RegForm
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

theorem Reg.restrict (q : Reg L f) (h : b ≤ L) : Reg b f := by
  intro e he
  obtain ⟨F,z⟩ := q e he
  exact ⟨F,fun x y a i t => z.inc x y a i (le_trans t h),
    fun x y a i t => z.diff x y a i (le_trans t h)⟩

theorem Pr.restrict (q : Pr L F f) (h : b ≤ L) : Pr b F f :=
  ⟨q.ok.restrict h,fun x hx => q.eqn x ⟨hx.1,le_trans hx.2 h⟩⟩

theorem Reg.shiftI (q : Reg L f) (hc : CompleteUnit R) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (h : b+x ≤ L) : I f (b+x)-I f b=I (fun t => f (b+t)) x := by
  let g := fun t => f (b+t)
  have p : Reg x g := q.translate hb h
  have z := p.zero hc hx
  have u (e : R) (he : 0 < e) :
      I f (b+x)-I f b ≤ I g x+e*(2*x+1) ∧ I g x ≤ I f (b+x)-I f b+e*(2*x+1) := by
    obtain ⟨F,m⟩ := q e he
    have n : Modulus x e g (fun t => F (b+t)) :=
      ⟨fun i j a l c => m.inc _ _ (by grind) (by grind) (by grind),
       fun i j a l c => m.diff _ _ (by grind) (by grind) (by grind)⟩
    let H := fun t => 2*F (b+t)
    let D := fun t => I f (b+t)-I g t
    have l (i j : R) (a : 0 ≤ i) (v : i ≤ j) (t : j ≤ x) : H i ≤ H j := by
      have := n.inc i j a v t
      unfold H; grind
    have k (i j : R) (a : 0 ≤ i) (v : i ≤ j) (t : j ≤ x) :
        -((j-i)*(H j-H i+2*e)) ≤ D j-D i ∧ D j-D i ≤ (j-i)*(H j-H i+2*e) := by
      have := m.error q hc (a:=b+i) (b:=b+j) (by grind) (by grind) (by grind)
      have y := n.error p hc a v t
      unfold g at y
      unfold D H g; grind
    have l₁ := patchVariation (g:=fun t => D t+2*e*t) hc hx l (by
      intro i j a v t; have := k i j a v t; grind)
    have l₂ := patchVariation (g:=fun t => -D t+2*e*t) hc hx l (by
      intro i j a v t; have := k i j a v t; grind)
    unfold D at l₁ l₂
    simp only [Semiring.add_zero] at l₁ l₂
    clear k l m n q p; grind
  have hp : 0 < 2*x+1 := by clear u; grind
  exact le_antisymm (tight (K:=2*x+1) hp (fun e he => (u e he).1))
    (tight (K:=2*x+1) hp (fun e he => (u e he).2))

theorem Pr.shift (p : Pr L F f) (hc : CompleteUnit R) (hb : 0 ≤ b) (h : b+c ≤ L) :
    Pr c (fun t => F (b+t)) (fun t => f (b+t)) := by
  refine ⟨p.ok.translate hb h,?_⟩
  intro t ht
  obtain ⟨l,d⟩ := ht
  have := p.ok.shiftI hc hb l (by grind)
  rw [Semiring.add_zero,p.eqn b ⟨hb,by grind⟩,p.eqn (b+t) ⟨by grind,by grind⟩]
  grind

#print axioms Pr.shift

end Short.RI
