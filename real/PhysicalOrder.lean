import PhysicalMaximum

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

open Prism.JunctionLink Arbor
variable {lengths:ℝ→ℝ→Prop}

theorem criticalSeparate {m:ℕ} {b:ℝ} (i:lengths L₁ L₂) (h:Separate K L₁ L₂ b m) :
    Possible K lengths CriticalRates m:=by
  obtain ⟨p,q,g,l,_,_,a,u⟩:=h
  obtain ⟨s,j,k⟩:=u 0 (by unfold Depth.Visible;simp)
  have v (n:ℕ) (hn:n<m):=a.2 _ ((a.1 _).mp (globalIff.mp (j n hn)))
  refine ⟨_,_,i,_,_,_,_,_,g,s,fun n hn=>(v n hn).1,?_,?_⟩
  · intro y z o hz
    rcases o.eq_or_lt with w|w
    · rw [w]
    exact (k y z w hz).1.le
  intro y z o hz e
  have h : y=z:=by
    by_contra w
    exact (k y z (lt_of_le_of_ne o w) hz).1.ne e
  subst z
  rw [Nat.sub_self,iteratedDeriv_succ,iteratedDeriv_zero]
  exact (v y hz).2.1.deriv

theorem criticalPeak (kp:1≤K) (l:0<L₁) (r:0<L₂)
    (full:lengths L₁ L₂) (cap:∀d e,lengths d e → d≤L₁ ∧ e≤L₂) :
    ∃n,Largest (Possible K lengths CriticalRates) n ∧
      Phi K L₁ L₂≤10^41*(1+(n:ℝ)) ∧ (n:ℝ)≤10^21*Phi K L₁ L₂:=by
  have zero : Possible K lengths CriticalRates 0:=by
    obtain ⟨_,⟨d,e,j,w,v,z,b,c,g,_⟩,_⟩:=comparable kp l r full
    exact ⟨d,e,j,w,v,z,b,c,g,fun _=>0,by simp [StationaryList]⟩
  have ub (n:ℕ) (p:Possible K lengths CriticalRates n) : (n:ℝ)≤10^21*Phi K L₁ L₂:=by
    obtain ⟨d,e,j,w,v,z,b,c,g,t⟩:=p
    exact countAt g (cap _ _ j).1 (cap _ _ j).2 (.inr t)
  obtain ⟨n,a,p⟩:=peak ⟨0,zero⟩ ub
  refine ⟨n,a,?_,p⟩
  have nn : 0≤(n:ℝ):=by positivity
  by_cases j:10^41≤Phi K L₁ L₂
  · obtain ⟨M,u,v,z⟩:=prescriptionRange kp l r j
    have q : (M:ℝ)≤(n:ℝ):=Nat.cast_le.mpr (a.2 _ (criticalSeparate full (z M u le_rfl).2))
    linarith
  linarith

/-- All three maxima exist. The stationary count includes multiplicities
    at positive rates. The two other counts include a possible minimum at zero. -/
def Growth (K L₁ L₂:ℝ) (lengths:ℝ→ℝ→Prop) :=
  ∃m n p,
    Largest (Possible K lengths GlobalRates) m ∧ Largest (Possible K lengths LocalRates) n ∧
    Largest (Possible K lengths CriticalRates) p ∧
    Phi K L₁ L₂≤10^41*(m:ℝ) ∧ m≤n ∧ (n:ℝ)≤10^21*Phi K L₁ L₂ ∧
    Phi K L₁ L₂≤10^41*(1+(p:ℝ)) ∧ (p:ℝ)≤10^21*Phi K L₁ L₂

theorem allMaxima (kp:1≤K) (l:0<L₁) (r:0<L₂)
    (full:lengths L₁ L₂) (cap:∀d e,lengths d e → d≤L₁ ∧ e≤L₂) :
    Growth K L₁ L₂ lengths:=by
  obtain ⟨m,n,a,b,v,w,q⟩:=globalAndLocal kp l r full cap
  obtain ⟨p,c,i,j⟩:=criticalPeak kp l r full cap
  exact ⟨m,n,p,a,b,c,v,w,q,i,j⟩

theorem physicalOrder (kp:1≤K) (l:0<L₁) (r:0<L₂) :
    Growth K L₁ L₂ (fun d e=>d=L₁ ∧ e=L₂) ∧ Growth K L₁ L₂ (fun d e=>d≤L₁ ∧ e≤L₂) :=
  ⟨allMaxima kp l r ⟨rfl,rfl⟩ (fun _ _ h=>⟨h.1.le,h.2.le⟩),
   allMaxima kp l r ⟨le_rfl,le_rfl⟩ (fun _ _ h=>h)⟩
#print axioms physicalOrder
#print axioms prescriptionRange
end RealRestart
