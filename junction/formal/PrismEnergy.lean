import PrismReal
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

theorem forceEnergy (hc : CompleteUnit R) (h : Density L ρ)
    (k : ∀ x,Inside L x → ρ x≤K) (l : 0≤L) (hr : 0<r)
    (p : Hom L r ρ F f) (a : F 0=1) (z : f L=0) : (f 0)^2≤r*K := by
  have w : Arbor.Edge L F f := by
    refine ⟨l,p.value,_,r,p.deriv,hr,?_⟩
    intro x i j
    have := mul_nonneg (mul_nonneg (le_of_lt hr)
      (show 0≤ρ x-1 by have := h.floor _ i; grind)) (show 0≤ -F x by grind)
    grind
  have b := (w.start hc (by intro; grind)).2 (by rw [a]; exact zero_le_one)
  have y (x : R) (i : Inside L x) : f x≤0 := by
    have e := down p.deriv hc i.1 i.2 (le_refl _) (a:=0) (fun t u v =>
      mul_nonneg (mul_nonneg (le_of_lt hr)
        (le_trans zero_le_one (h.floor _ ⟨le_trans i.1 u,v⟩))) (b _ ⟨le_trans i.1 u,v⟩))
    grind
  have A := p.deriv.product p.deriv hc
  have B := (p.value.product p.value hc).scale hc (r*K)
  have e := down (A.minus B hc) hc (le_refl _) l (le_refl _) (a:=0) (by
    intro x i j
    have v : Inside L x := ⟨i,j⟩
    have := mul_nonneg (mul_nonneg (le_of_lt hr) (show 0≤K-ρ x by have := k _ v; grind))
      (mul_nonneg (b _ v) (show 0≤ -f x by have := y _ v; grind))
    unfold flux
    grind)
  have hk := le_trans zero_le_one (le_trans (h.floor _ (endpoint l)) (k _ (endpoint l)))
  have := mul_nonneg (mul_nonneg (le_of_lt hr) hk) (sq_nonneg (a:=F L))
  rw [z,a] at e
  grind

theorem cap (h : Reflector ρ L K r j₀) (hr : 0<r) (k : 0<K) :
    0≤j₀.v ∧ r*j₀.v^2≤K := by
  rcases h with ⟨_,rfl⟩|⟨p,d,rfl⟩
  · simp only [High.zeroJ]; grind
  obtain ⟨f,t,a,z,e⟩ := d.traces (le_of_lt hr)
  refine ⟨(d.model.tail (le_of_lt hr)).nn,?_⟩
  have y := forceEnergy p.complete p.speed p.upper (le_of_lt p.len) hr
    (homogeneousEdge t) a z
  rw [show f 0= -(r*d.model.rho r) by grind] at y
  apply (mul_le_mul_iff_of_pos_left hr).mp
  change r*(r*(d.model.rho r)^2)≤r*K
  grind

theorem Load.cap (p : Load L K ρ U) (k : 0<K) (hr : 0<r) :
    0≤K⁻¹*(U (K⁻¹*r)).v ∧ r*(K⁻¹*(U (K⁻¹*r)).v)^2≤1 := by
  have i := inv_pos_iff.mpr k
  obtain ⟨a,b⟩ := Prism.cap (p.actual _ (mul_pos i hr)) (mul_pos i hr) k
  have t := mul_le_mul_of_nonneg_left b (le_of_lt i)
  rw [Field.inv_mul_cancel (show K≠0 by grind)] at t
  exact ⟨mul_nonneg (le_of_lt i) a,by grind⟩

#print axioms Load.cap

end Prism
