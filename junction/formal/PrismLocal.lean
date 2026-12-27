import PrismEnvelope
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

variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

theorem segment {κ : Kernel L} (h : Realizes (coeff κ.op (mono n) L) U)
    (l : 0≤L) (m : L≤1) (t : n=0 ∨ n=1)
    (u : ∀ x,Inside L x → κ.w x≤K) (a : 0≤r) (s : 2*K*r≤1) :
    YLow.Segment K (L^n) (U r) := by
  have y (i : Nat) := nn (κ.op.poly n) (powerNN L n) i _ (endpoint l)
  refine (series h y ?_ a s).1
  intro i
  have p := y (i+1)
  change 0≤coeff κ.op (mono n) L (i+1) at p
  rcases t with e|e <;> subst n
  · exact ratio u l m (by grind) (by
      simp only [Semiring.natCast_succ,Semiring.natCast_zero]; grind) _
  have z := ratio (n:=1) (κ:=κ) u l m (D:=6) (by grind) (by
    simp only [Semiring.natCast_succ,Semiring.natCast_zero]; grind) i
  grind

theorem Frame.localData (p : Frame L ρ T φ) (hc : CompleteUnit R) (m : L≤1)
    (u : ∀ x,Inside L x → ρ x≤K) (a : 0≤r) (s : 2*K*r≤1) :
    YLow.Segment K 1 (T r).C ∧ YLow.Segment K L (T r).S := by
  have h := segment (p.cos hc p.density) p.length m (Or.inl rfl) u a s
  have v := segment (p.sin hc p.density) p.length m (Or.inr rfl) u a s
  rw [Semiring.pow_zero] at h
  rw [show L^1=L by grind] at v
  exact ⟨h,v⟩

theorem offsetData {κ : Kernel (1:R)}
    (h : Realizes (shift (coeff κ.op (mono 0) 1)) P)
    (u : ∀ x,Inside 1 x → κ.w x≤K)
    (a : 0≤r) (s : 2*K*r≤1) : Offset K (P r) := by
  let f := coeff κ.op (mono 0) 1
  have l : 0≤(1:R) := zero_le_one
  have j : ∀ i,0≤f i := fun i => nn (κ.op.poly 0) (powerNN 1 0) i _ (endpoint l)
  have y : ∀ i,2*f (i+1)≤K*f i := ratio u l (le_refl _) (by grind)
    (by simp only [Semiring.natCast_succ,Semiring.natCast_zero]; grind)
  obtain ⟨p,q⟩ := series h (fun i => j (i+1)) (fun i => y (i+1)) a s
  have v := y 0
  rw [show f 0=1 from Semiring.pow_zero _] at v
  have k : 0≤K := by have := j 1; grind
  have g : K*f 1≤K^2 := by have := mul_le_mul_of_nonneg_left v k; have := sq_nonneg (a:=K); grind
  obtain ⟨α,β,t,w,z,i,d,b⟩ := q
  obtain ⟨α₁,β₁,t₁,w₁,z₁,i₁,d₁,b₁⟩ := p.deriv
  refine ⟨⟨α,β,t,w,le_trans z (show 2*f 1≤K by grind),i,d,b⟩,
    ⟨α₁,β₁,t₁,w₁,le_trans z₁ g,i₁,d₁,b₁⟩,f 3,?_,?_⟩
  · have t := c3 κ _ (endpoint l)
    rw [show mono 6 (1:R)=1 by unfold mono; grind] at t
    exact t
  have z := h.second.low a
  change delta (delta (shift f)) 0≤_ at z
  simp only [delta,shift,Semiring.natCast_succ,Semiring.natCast_zero] at z
  grind

end Prism
