import BackdropPair
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable [Euclidean R] {L : R} {ρ : R → R} {U V : R → YLow.Jet R}
variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R} {P : R → YLow.Jet R}
open Backdrop

theorem background (hc : CompleteUnit R) (hk : 1≤K)
    (p₀ : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
    (hr : 0<r) (hw : 1≤K*r) (j : 2*(φ₁ r+φ₂ r)=3) (z : Z^2=K*r) (hz : 1≤Z)
    (a₀ : 0<a) (cut : 1024000*a^2=1)
    (gap : ¬Mode d (K⁻¹*(32*a^2)) w₁)
    (S M : Table R) (hs : ∀ x,0<x → S 0 x=(T (K⁻¹*x)).S.v)
    (hm : ∀ x,0<x → M 0 x=K⁻¹*((P (K⁻¹*x)).v+(T (K⁻¹*x)).S.v*(U (K⁻¹*x)).v))
    (js : ∀ n,Moments.Ladder S n) (jm : ∀ n,Moments.Ladder M n) :
    ∃ f : Bridge.Map R,
      (∀ x,0<x → f (real x)=real (Witness.operator S M x)) ∧
      0≤Witness.operator S M (a^2) ∧
      (∀ z,Slit z → ∀ n,Germ n f z) ∧
      (∀ z,mag z≤13*a^2 → (∀ n,Germ n f z) ∧
        mag (f z)≤(2^80)^100 * Witness.operator S M (a^2)) ∧
      (∀ z : C R,a≤4*z.re → mag z≤2*Z →
        mag (f (z*z))≤(2^80)^100*(1+mag z)^100*Witness.operator S M (a^2)) := by
  obtain ⟨F,G,p⟩ := pairData p₀ hc (by grind) hr hw j (sq_nonneg (a:=a))
  obtain ⟨μ,ω,q⟩ := channel hc hk cut p₀.behind gap
  have reg (u : C R) (h : Slit u) : Good (full F G μ ω) u :=
    (p.fg u).full (p.gg u) (q.regular (Pole.gapSlit q.pos h))
  have x (t : R) (l : 0<t) : (full F G μ ω).val (real t)=real (M 0 t) := by
    change G.val (real t)+F.val (real t)*Pole.value μ (Pole.residues ω) (real t)=_
    rw [p.fa _ l,p.ga _ l,q.axis _ l,hm _ l]
    apply Bridge.ext <;> simp <;> grind
  have i : ∀ t,0<t → Backdrop.op F (full F G μ ω) (real t)=real (Witness.operator S M t) :=
    fun _ l => realOp (fun _ _ => p.fg _) (fun _ k => reg _ (Or.inl k))
      (fun _ k => by rw [p.fa _ k,hs _ k]) x (js 2) (jm 2) l
  have v := i _ (square a₀)
  obtain ⟨x,e,y,l,g,w,f,b,o⟩ := p.data
  refine ⟨_,i,centerNN q sq_nonneg f b v,fun u h => (p.fg u).op (reg u h),?_,?_⟩
  · intro u l
    have h := windowSmall hw cut l
    obtain ⟨c,d,m⟩ := o _ _ h
    exact ⟨(p.fg u).op ((p.fg u).full (p.gg u) (q.onWindow h)),outer q h f b v c d m⟩
  intro u l k
  have h := windowLarge hz z a₀ cut l k
  obtain ⟨c,d,m⟩ := o _ _ h
  rw [←Moments.pow_mul_base]
  exact outer q h f b v c d m

#print axioms background
end Prism
