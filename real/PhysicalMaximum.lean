import PhysicalDepth

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

open Prism.JunctionLink Arbor Set

/-- The predicate on the two reflecting lengths may specify either exact
    lengths or caps. Zero lengths are allowed for upper bounds. -/
def Possible (K:ℝ) (lengths:ℝ→ℝ→Prop) (P:(ℝ→ℝ)→ℕ→Prop) (n:ℕ) :=
  ∃d e:ℝ,lengths d e ∧ ∃(w v z:ℝ→ℝ) (b c:ℝ) (g:Medium w v z b c d e K),
    P (physicalMean g complete) n

def Largest (T:ℕ→Prop) (n:ℕ) := T n ∧ ∀ j,T j → j≤n

theorem highest {T:ℕ→Prop} (h:∃n,T n) {N:ℕ} (cap:∀n,T n → n≤N) :
    ∃n,Largest T n:=by
  induction N with
  | zero =>
    obtain ⟨m,p⟩:=h
    exact ⟨m,p,fun j t=>le_trans (cap _ t) (Nat.zero_le _)⟩
  | succ N ih =>
    by_cases p:T (N+1)
    · exact ⟨N+1,p,cap⟩
    apply ih
    intro n c
    have u:=cap _ c
    have v:n≠N+1:=by intro q;rw [q] at c;contradiction
    omega

theorem peak {T:ℕ→Prop} (h:∃n,T n) (ub:∀ n,T n → (n:ℝ)≤x) :
    ∃n,Largest T n ∧ (n:ℝ)≤x:=by
  obtain ⟨N,q⟩:=exists_nat_gt x
  obtain ⟨m,a⟩:=highest h (N:=N) (by
    intro n t
    have z:=(ub _ t).trans q.le
    exact_mod_cast z)
  exact ⟨m,a,ub _ a.1⟩

variable {lengths:ℝ→ℝ→Prop}

theorem comparable (kp:1≤K) (l:0<L₁) (r:0<L₂) (e:lengths L₁ L₂) :
    ∃n,Possible K lengths GlobalRates n ∧ Phi K L₁ L₂≤10^41*(n:ℝ):=by
  obtain ⟨u,k,i,_,P,Q,g,s,v,h,_,a⟩:=polynomialOrder kp l r
  refine ⟨s.length,⟨_,_,e,_,_,_,_,_,g,s,rfl,v,fun x t=>globalIff.mp (h x t)⟩,?_⟩
  apply unquartic (by positivity)
  rw [mul_pow]
  have w:=(scorePhi kp i).2.2
  linarith [show (0:ℝ)≤(s.length:ℝ)^4 by positivity]

theorem localPossible {n:ℕ} (a:Possible K lengths GlobalRates n) :
    Possible K lengths LocalRates n:=by
  obtain ⟨d,e,j,w,v,z,b,c,g,h⟩:=a
  exact ⟨d,e,j,w,v,z,b,c,g,localOfGlobal h⟩

theorem globalAndLocal (kp:1≤K) (l:0<L₁) (r:0<L₂)
    (full:lengths L₁ L₂) (cap:∀d e,lengths d e → d≤L₁ ∧ e≤L₂) :
    ∃m n,Largest (Possible K lengths GlobalRates) m ∧ Largest (Possible K lengths LocalRates) n ∧
    Phi K L₁ L₂≤10^41*(m:ℝ) ∧ m≤n ∧ (n:ℝ)≤10^21*Phi K L₁ L₂:=by
  obtain ⟨s,a,z⟩:=comparable kp l r full
  have h (n:ℕ) (p:Possible K lengths LocalRates n) : (n:ℝ)≤10^21*Phi K L₁ L₂:=by
    obtain ⟨d,e,j,w,v,z,b,c,g,t⟩:=p
    exact countAt g (cap _ _ j).1 (cap _ _ j).2 (.inl t)
  obtain ⟨n,u,v⟩:=peak ⟨s,localPossible a⟩ h
  obtain ⟨m,w⟩:=highest ⟨s,a⟩ (fun j t=>u.2 j (localPossible t))
  refine ⟨m,n,w,u,?_,u.2 _ (localPossible w.1),v⟩
  exact z.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (w.2 s a)) (by positivity))
#print axioms globalAndLocal
end RealRestart
