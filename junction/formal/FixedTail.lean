import PrismAdmittance
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI Arbor Short.Taylor YLow Bridge DiskProof
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {s a x u y m r L K : R}
variable {ρ : R → R} {U : R → Jet R}

/-- A pole is controlled relative to its real value at a², without
    any upper restriction on the modulus of the complex square root. -/
theorem fixedTailPole (ha : 0<a) (hx : a≤4*x) (hr : 0<r)
    (hn : 0≤u) (hm : 0≤m) (h : m^2=x^2+y^2)
    (e : u^2=(r+x^2-y^2)^2+(2*x*y)^2) :
    0<u ∧ a*(r+a^2)≤64*m*u := by
  have px : 0<x := by grind
  have xl : x≤m := sq_le hm (by have := sq_nonneg (a:=y); grind)
  have pos : 0<m := by grind
  have mn := sq_nonneg (a:=m)
  have ax := High.angle hn hm h e
  have q := mul_pos px (show 0<r+m^2 by grind)
  have v : 0<u := (mul_lt_mul_iff_of_pos_left pos).mp (by grind)
  have aa := DiskProof.powWeak (le_of_lt ha) (show a≤4*m by grind) 2
  have b := mul_le_mul_of_nonneg_left
    (show r+a^2≤16*(r+m^2) by grind) (le_of_lt ha)
  have d := mul_le_mul_of_nonneg_right hx (show 0≤r+m^2 by grind)
  exact ⟨v,by grind⟩

variable [Euclidean R]

theorem fixedTailModes {P : Bridge.Arm R} (p : Bridge.Modes (a^2) P) (ha : 0<a)
    (z : C R) (hx : a≤4*z.re) :
    a*mag (P.response (z*z))≤64*mag z*P.jet.v := by
  have loc := fun i => fixedTailPole ha hx (p.spectral.pole i)
    (magNN _) (magNN z) (magSq z) (shiftSquare (P.μ i) z)
  obtain ⟨f,l,e⟩ := p.shifted (square ha)
    (show Safe P (z*z) from fun i => (loc i).1)
  apply l.bound ha
  intro n
  have m : ∀ i,a*mag (f i)≤64*mag z*P.mass i := by
    intro i
    apply (mul_le_mul_iff_of_pos_right (loc i).1).mp
    rw [Semiring.mul_assoc a (mag (f i)),e i]
    have := mul_le_mul_of_nonneg_right (loc i).2 (p.spectral.mass i)
    grind
  have q := Count.sum_mono (n:=n) (x:=fun i => a*mag (f i))
    (y:=fun i => 64*mag z*P.mass i) (fun i _ => m i)
  rw [Count.sum_scale (fun i => mag (f i)),Count.sum_scale P.mass] at q
  exact le_trans q (mul_le_mul_of_nonneg_left (p.spectral.val.1 n)
    (by have := magNN z; grind))

theorem Load.fixedLinear (p : Load L K ρ U) (k : 0<K) (sp : 0<s) (ha : 0<a)
    (eq : a^2=K*s) :
    ∃ f : Map R, (∀ t,0<t → f (real (K*t))=real (K⁻¹*(U t).v)) ∧
      (∀ n, Bridge.Family Slit n f) ∧
      ∀ z : C R, a≤4*z.re → a*mag (f (z*z))≤64*mag z*(K⁻¹*(U s).v) := by
  rcases p.actual s sp with ⟨l,g⟩|⟨v,q,_⟩
  · refine ⟨fun _ => real 0,?_,fun _ => (Bridge.Entire.const _).family,?_⟩
    · intro t ht
      rcases p.actual _ ht with ⟨_,j⟩|⟨d,_,_⟩
      · rw [j]; unfold High.zeroJ; dsimp; grind
      have := d.len; grind
    intro z _
    rw [magReal (le_refl _),g]
    unfold High.zeroJ; dsimp; grind
  refine ⟨(q.bridgeArm 0).response,?_,?_,?_⟩
  · intro t ht
    rw [q.onReal _ (le_of_lt ht),p.agrees q ht]
  · intro n
    obtain ⟨_,j⟩ := q.bridgeTails (le_refl 0) n
    exact j.regular
  intro z h
  have v := fixedTailModes (q.bridgeModes (le_of_lt (square ha))) ha z h
  have u : (q.bridgeArm (a^2)).jet.v=K⁻¹*(U s).v := by
    rw [p.agrees q sp]
    change K⁻¹*q.model.rho (K⁻¹*a^2)=_
    rw [eq,←Semiring.mul_assoc,Field.inv_mul_cancel (show K≠0 by grind),Semiring.one_mul]
  rw [u] at v
  exact v

#print axioms Load.fixedLinear

theorem fixedTailSquare (ha : 0<a) (hl : a≤4*m) (hu : 0≤u)
    (b : a*y≤64*m*u) : y≤(256*m*m*(a^2)⁻¹)^2*u := by
  have s : 0<a^2 := square ha
  have m0 : 0≤m := by grind
  let v := 256*m*m*(a^2)⁻¹
  have e : v*a^2=256*m*m := by
    unfold v
    rw [Semiring.mul_assoc,Field.inv_mul_cancel (show a^2≠0 by grind),Semiring.mul_one]
  have v1 : 1≤v := by
    apply (mul_le_mul_iff_of_pos_right s).mp
    rw [e]
    have := DiskProof.powWeak (le_of_lt ha) hl 2
    have := sq_nonneg (a:=m)
    grind
  have d : y≤v*u := by
    apply (mul_le_mul_iff_of_pos_left s).mp
    rw [←Semiring.mul_assoc,show a^2*v=v*a^2 by grind,e]
    have h := mul_le_mul_of_nonneg_left b (le_of_lt ha)
    have q := mul_le_mul_of_nonneg_right hl (mul_nonneg m0 hu)
    grind
  have w : v≤v^2 := by
    have := mul_le_mul_of_nonneg_left v1 (show 0≤v by grind)
    grind
  exact le_trans d (mul_le_mul_of_nonneg_right w hu)

/-- Scaled analytic response on the slit plane and a uniform relative
    estimate to the right of the line re z = a/4. -/
theorem Load.fixedTail (p : Load L K ρ U) (k : 0<K) (sp : 0<s) (ha : 0<a)
    (eq : a^2=K*s) :
    ∃ f : Map R, (∀ t,0<t → f (real (K*t))=real (K⁻¹*(U t).v)) ∧
      (∀ n, Bridge.Family Slit n f) ∧
      ∀ z : C R, a≤4*z.re →
        mag (f (z*z))≤(256*mag z*mag z*(a^2)⁻¹)^2*(K⁻¹*(U s).v) := by
  obtain ⟨f,g,i,b⟩ := p.fixedLinear k sp ha eq
  refine ⟨f,g,i,?_⟩
  intro z h
  have l : z.re≤mag z := sq_le (magNN z)
    (by rw [magSq]; have := sq_nonneg (a:=z.im); grind)
  exact fixedTailSquare ha (show a≤4*mag z by grind)
    (mul_nonneg (le_of_lt (inv_pos_iff.mpr k)) (Prism.cap (p.actual _ sp) sp k).1) (b z h)

#print axioms Load.fixedTail

end Prism
