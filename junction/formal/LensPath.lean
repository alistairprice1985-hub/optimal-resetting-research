import LensLeg
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
open Short.RI Short.Vol Short.Taylor Optical Correct.Barrier
namespace Optical.Lens
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q : Nat → R} {f g w F G : R → R} {u v z U V W : C R}

variable {α β : R → Nat → R} {δ ε Δ τ A D K : R} {P Q Y₀ : R → C R} {Z : C R}

variable {f₀ f₁ f₂ f₃ : Map R}
structure Factor (f : Map R) : Prop where
  regular : ∀ n z, Germ n f z
  close : ∀ z,16*mag z≤1 → 2*mag (f z-real 1)≤1

structure Path (T V W : R → YLow.Jet R) (b c : R) (S U A : Map R) : Prop where
  first : Factor S
  second : Factor U
  third : Factor A
  agree : ∀ t,0≤t → S (real t)=real (T t).v ∧
    U (real t)=real (c⁻¹*(V t).v) ∧ A (real t)=real (b⁻¹*c⁻¹*(W t).v)

theorem Leg.unit (p : Leg 1 f f₀) : Factor f₀ :=
  ⟨p.regular,fun z i => by have := p.near z i;grind⟩

theorem Leg.normal (p : Leg a f f₀) (i : 0<a) :
    Leg 1 (fun x => a⁻¹*f x) (fun z => real a⁻¹*f₀ z) := by
  have l := inv_pos_iff.mpr i
  refine ⟨fun n z => (Germ.const _).mul (p.regular n z),?_,?_⟩
  · intro t h;rw [p.agree t h];apply Bridge.ext <;>simp <;>grind
  intro z j
  have y := Field.inv_mul_cancel (show a≠0 by grind)
  rw [show real a⁻¹*f₀ z-real 1=real a⁻¹*(f₀ z-real a) by
    apply Bridge.ext <;>simp <;>grind,magMul,magReal (le_of_lt l)]
  have := mul_le_mul_of_nonneg_left (p.near z j) (le_of_lt l)
  grind

theorem Leg.twice (p : Leg 1 f f₀) (q : Leg 1 g f₁) :
    Factor (fun z => f₀ z*f₁ z) := by
  refine ⟨fun n z => (p.regular n z).mul (q.regular n z),?_⟩
  intro z h
  have a := p.near z h
  have b := q.near z h
  have w := floorSub (f₁ z) (real 1)
  rw [magReal zero_le_one] at w
  have i := cprod (le_refl (mag (f₀ z-real 1))) (show mag (f₁ z)≤2 by grind)
  rw [show f₀ z*f₁ z-real 1=(f₀ z-real 1)*f₁ z+(f₁ z-real 1) by apply Bridge.ext <;>simp <;>grind]
  have := cnorm i (le_refl (mag (f₁ z-real 1)))
  grind

variable {κ : Kernel (1:R)} {σ : Kernel c} {C₀ S₀ A₀ B₀ : R → R → R}
  {P₀ T₀ V₀ W₀ : R → YLow.Jet R}
theorem path (hc : CompleteUnit R) (i : 0<b)
    (h : Short.Vol.Path b c κ σ C₀ S₀ A₀ B₀) (u : ∀ x,Inside 1 x → κ.w x≤1)
    (m : Matches b c C₀ S₀ B₀ P₀ T₀ V₀ W₀) : ∃ S U A, Path T₀ V₀ W₀ b c S U A := by
  have j := h.last
  have k := h.length
  have v (x : R) (l : Inside c x) : σ.w x≤1 := by
    rw [h.same x l]
    obtain ⟨a,t⟩ := l
    exact u _ ⟨by grind,by grind⟩
  obtain ⟨S,p⟩ := leg hc (x:=1) ⟨zero_le_one,le_refl _⟩ (le_refl _) u
    h.full.sin h.full.cos (D:=6) (by grind) (by grind)
  obtain ⟨X,q⟩ := leg hc (x:=b) ⟨le_of_lt i,by grind⟩ (le_refl _) u
    h.full.cos h.full.cos (D:=2) (by grind) (by grind)
  obtain ⟨Y,r⟩ := leg hc (x:=b) ⟨le_of_lt i,by grind⟩ (le_refl _) u
    h.full.sin h.full.cos (D:=6) (by grind) (by grind)
  obtain ⟨Z,s⟩ := leg hc (x:=c) ⟨le_of_lt j,le_refl _⟩ (by grind) v
    h.suffix.sin h.suffix.cos (D:=6) (by grind) (by grind)
  have one (x : R) : mono 1 x=x := by unfold mono;rw [Semiring.pow_succ,Semiring.pow_zero];grind
  rw [one] at p r s
  rw [show mono 0 b=1 by unfold mono;rw [Semiring.pow_zero]] at q
  refine ⟨_,_,_,p.unit,q.twice (s.normal j),(r.normal i).twice (s.normal j),?_⟩
  intro t l
  obtain ⟨_,e,a,z⟩ := m.identify t l
  rw [p.agree t l,q.agree t l,r.agree t l,s.agree t l,e,a,z]
  exact ⟨rfl,by apply Bridge.ext <;>simp <;>grind,by apply Bridge.ext <;>simp <;>grind⟩
#print axioms path
end Optical.Lens
