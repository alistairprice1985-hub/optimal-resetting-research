import CorrectPrepare
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
namespace Study
variable (a : Study R)
theorem chain :
    ∃ s : Segments R, 1≤4*s.η ∧ 6*s.D=1 ∧ 360*s.w=1 ∧ s.ℓ=a.ℓ ∧ s.Δ=a.Δ ∧
      (Late (fun i => (a.f i).a=0) → Late (fun i => (s.f i).a=0)) := by
  obtain ⟨ν,d,C,w,g⟩ := budget R
  obtain ⟨D,u,h,m,n,j⟩ := a.prepare g.dp
  obtain ⟨η,τ,k,v,t⟩ := a.selected
  let σ := fun i => τ (i+n)
  have l : Cofinal σ := fun i => Nat.le_trans (show i≤i+n by omega) (k (i+n))
  have et : Lim (fun i => (a.a (σ i)).eta) η :=
    t.pick (σ:=fun i => i+n) (fun i => by change i≤i+n;omega)
  have cert (i : Nat) := (a.a (σ i)).makeCase a.hc g
    (j (σ i) (Nat.le_trans (show n≤i+n by omega) (k (i+n))))
  let f := fun i => Classical.choose (cert i)
  have data (i : Nat) : (f i).e=(a.f (σ i)).e ∧ (f i).a=(a.f (σ i)).a ∧
      (f i).scaled=(a.f (σ i)).scaled ∧ (f i).w=w ∧ (f i).D=u (σ i) ∧
      (f i).C=C ∧ (f i).d=d ∧ (f i).A=(a.a (σ i)).A ∧
      (f i).B*((a.a (σ i)).eta*(f i).ell)=1 := Classical.choose_spec (cert i)
  have len (i : Nat) : (f i).scaled^2=a.S^2+(f i).e*a.Δi (σ i) := by
    rw [(data i).2.2.1,(data i).1];exact a.len _
  have base (i : Nat) : a.α ≤ (f i).A 1 := by
    rw [(data i).2.2.2.2.2.2.2.1];exact (a.basic _).1
  let s : Segments R :=
    ⟨f,fun i => a.Δi (σ i),fun i => (a.a (σ i)).eta,a.Δ,D,d,a.S,η,a.ℓ,a.α,w,C,
      a.sp,a.ratio,a.initial,len,base,fun i => (data i).2.2.2.2.2.2.2.2,
      (a.eLim.pick l).congr (fun i => (data i).1.symm) rfl,a.lim.pick l,
      (m.pick l).congr (fun i => (data i).2.2.2.2.1.symm) rfl,
      (Lim.const d).congr (fun i => (data i).2.2.2.2.2.2.1.symm) rfl,
      et,(Lim.const w).congr (fun i => (data i).2.2.2.1.symm) rfl,
      (Lim.const C).congr (fun i => (data i).2.2.2.2.2.1.symm) rfl,by grind,by grind,g.dp⟩
  refine ⟨s,v,h,g.term,rfl,rfl,fun z => ?_⟩
  exact (z.pick l).imp (fun i r => (data i).2.1.trans r)

theorem sharp :
    16*a.ξ ≤ 3645*a.Δ^4 ∧
    (Late (fun i => (a.f i).a=0) → 64*a.ξ ≤ 10935*a.Δ^4) := by
  obtain ⟨s,h,k,p,j,l,z⟩ := a.chain
  obtain ⟨g,q⟩ := divide (show (0:R)<320 by grind) 1
  have u : 64*s.ℓ^4=1 := by
    have e : (4*a.ℓ)^4=4 := by rw [a.root,show a.ξ^4=(a.ξ^2)^2 by grind,a.square];grind
    rw [j];grind
  have r := s.correction a.hc (g:=g) (by grind)
  have y : a.ξ ≤ 16*(s.η*s.ℓ) := by
    have := mul_le_mul_of_nonneg_right h (le_of_lt a.lp)
    rw [j,←a.root]
    grind
  have w : 11520*(s.η*s.ℓ)*s.D^2*g=s.η*s.ℓ := by
    rw [show 11520*(s.η*s.ℓ)*s.D^2*g=(s.η*s.ℓ)*(6*s.D)^2*(320*g) by grind,k,q];grind
  rw [←l]
  refine ⟨by have := r.1;grind,?_⟩
  intro e
  have := r.2 (z e)
  grind
#print axioms sharp
end Study
end Correct
