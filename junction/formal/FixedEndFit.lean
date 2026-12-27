import OpticComplex
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
open Short.Vol Short.RI Correct.Barrier
namespace Optical.Taper.End
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y a b c d e h u v A B C' D H K L M X Y Z δ α β γ ε κ ℓ T P q Δ : R}
variable {j i n m k N : Nat} {w₀ w₁ E₀ : R → R} {p l τ : Nat → R}

/-- Identical tile prescription with independent terminal speed T. -/
def EndFitted (B T L : R) : List (Tile R) → (R → R) → Prop
  | [], w => ∀ x, 0 < x → x < L → w x = T
  | J::js, w => 0 ≤ J.len ∧
      (∀ x, 0 < x → x < J.len → w x = B*J.σ x^2) ∧
      EndFitted B T L js (fun x => w (J.len+x))

variable {w w' u' E : R → R} {js : List (Tile R)} {l : R} {z W : C R}
section
variable {f g F G : R → R}
theorem EndFitted.length (h : EndFitted B T L js w) : 0≤width js := by
  induction js generalizing w with
  | nil => rw [width];exact le_refl _
  | cons J js ih =>
    rw [EndFitted] at h
    have := ih h.2.2
    rw [width];grind
theorem EndFitted.realSignal (h : EndFitted B T L js w)
    (c : ∀ J ∈ js, Calibrated J y) (p : Edge w (width js+L) r 0 f g)
    (u : g (width js+L)=0) (q : Trace u' L K r F G)
    (j : ∀ x,0<x → x<L → u' x=T)
    (e : Switch.BM.Exponential E) (eq : y=E (-2*s)) (i : 0≤l) (k : r*B=l^2-1) :
    ∃ U, Signal (real l) (real (E (-2*s*l))) (real (f 0)) (real (-g 0)) U (real (-G 0)*U) js := by
  induction js generalizing w f g with
  | nil =>
    rw [EndFitted] at h
    rw [width,show (0:R)+L=L by grind] at p u
    have m := tailMatch p q u (by intro x a b;rw [h x a b,j x a b])
    refine ⟨real (f 0),rfl,?_⟩
    rw [m]
    apply Bridge.ext <;> simp <;> grind
  | cons J js ih =>
    rw [EndFitted] at h
    rw [width,Semiring.add_assoc] at p u
    have t := edgeShift (b:=width js+L) p h.1 (le_refl _)
    obtain ⟨U,z⟩ := ih h.2.2 (fun j hj => c j (List.mem_cons.mpr (Or.inr hj))) t u
    rw [Semiring.add_zero] at z
    obtain ⟨T,v,a,b⟩ := (c J (List.mem_cons.mpr (Or.inl rfl))).phase p.complete e h.1 eq i
    have g0 : J.len≤J.len+(width js+L) := by
      have := h.2.2.length
      have := q.d.len
      grind
    obtain ⟨x1,x2⟩ := oneTile (J:=J) p g0 h.2.1 k
    refine ⟨U,?_⟩
    rw [Signal]
    exact ⟨fun t => real (f t),fun t => real (-g t),T,x1,x2,v,a,b,rfl,rfl,z⟩
end
variable {F G f g : R → C R}
theorem EndFitted.complexSignal (h : EndFitted B T L js w) (hc : CompleteUnit R)
    (c : ∀ J ∈ js, Phase J z W) (p : Ode z B w (width js+L) F G)
    (u : G (width js+L)=real 0) (q : Ode z B w' L f g)
    (j : ∀ x,0<x → x<L → w' x=T)
    (a : f 0=real 1) (b : g L=real 0) (l : 0≤L) (t : 0<B) :
    ∃ U, Signal z W (F 0) (real 0-G 0) U ((real 0-g 0)*U) js := by
  induction js generalizing w F G with
  | nil =>
    rw [EndFitted] at h
    rw [width,show (0:R)+L=L by grind] at p u
    have m := p.terminal q hc l (by intro x i k;rw [h x i k,j x i k]) u b a
    refine ⟨F 0,rfl,?_⟩
    rw [m]
    apply Bridge.ext <;> simp <;> grind
  | cons J js ih =>
    rw [EndFitted] at h
    rw [width,Semiring.add_assoc] at p u
    have t0 : Ode z B (fun x => w (J.len+x)) (width js+L)
        (fun x => F (J.len+x)) (fun x => G (J.len+x)) :=
      ⟨p.first.shift hc h.1 (le_refl _),p.second.shift hc h.1 (le_refl _)⟩
    obtain ⟨U,d⟩ := ih h.2.2 (fun j hj => c j (List.mem_cons.mpr (Or.inr hj))) t0 u
    rw [Semiring.add_zero] at d
    obtain ⟨T,v,e0,e1⟩ := c J (List.mem_cons.mpr (Or.inl rfl))
    have g0 : J.len≤J.len+(width js+L) := by have := h.2.2.length;grind
    refine ⟨U,?_⟩
    rw [Signal]
    refine ⟨F,fun x => real 0-G x,T,?_,?_,v,e0,e1,rfl,rfl,d⟩
    · apply (p.first.restrict g0).change
      intro x _ _
      apply Bridge.ext <;> simp <;> grind
    apply ((CP.const hc (real 0)).minus (p.second.restrict g0) hc).change
    intro x i k
    rw [h.2.1 x i k,show B*J.σ x^2*B⁻¹=J.σ x^2*(B*B⁻¹) by grind,Field.mul_inv_cancel (by grind)]
    apply Bridge.ext <;> simp <;> grind

theorem passiveTail (hc : CompleteUnit R) (p : Ode z B w L F G) (l : 0≤L) (h : 0<B)
    (eq : ∀ t,0<t → t<L → 0≤w t) (a : G L=real 0) (j : F 0=real 1) :
    Tail L z (fun t => (F t).re) (fun t => (F t).im) (fun t => (G t).re) (fun t => (G t).im) := by
  obtain ⟨u,v,p1,p2,e⟩ := p.first
  obtain ⟨x,y,q1,q2,m⟩ := p.second
  have re (t : R) (i : 0<t) (k : t<L) := (e t i k).1
  have im (t : R) (i : 0<t) (k : t<L) := (e t i k).2
  refine ⟨l,?_,?_,⟨x,y,q1,q2,?_⟩,by rw [j];exact ⟨rfl,rfl⟩,by rw [a];exact ⟨rfl,rfl⟩⟩
  · have b := q1.reg hc
    refine ⟨b,?_⟩
    intro t ht
    have y := p1.delta (Pr.primitive b hc) hc (le_refl _) ht.1 ht.2
      (fun s i k => (re _ i (lt_of_lt_of_le k ht.2)).symm)
    rw [b.zero hc l] at y;grind
  · have b := q2.reg hc
    refine ⟨b,?_⟩
    intro t ht
    have y := p2.delta (Pr.primitive b hc) hc (le_refl _) ht.1 ht.2
      (fun s i k => (im _ i (lt_of_lt_of_le k ht.2)).symm)
    rw [b.zero hc l] at y;grind
  intro t i k
  obtain ⟨r,s⟩ := m t i k
  refine ⟨w t*B⁻¹,mul_nonneg (eq _ i k) (le_of_lt (inv_pos_iff.mpr h)),?_⟩
  dsimp only at r s
  rw [←r,←s]
  simp only [mulRe,mulIm,subRe,subIm,realRe,realIm];grind

#print axioms EndFitted.realSignal
#print axioms EndFitted.complexSignal
#print axioms passiveTail
end Optical.Taper.End
