import Count
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper Moments
namespace Count
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {x y u : Nat → R} {a b c A B Z D K : R} {n k p : Nat}

theorem dyadicBracket (hc : CompleteUnit R) (k : 1 ≤ K) :
    ∃ p : Nat, K ≤ (2:R)^p ∧ (2:R)^p ≤ 2*K := by
  have pos : 0 < K := by grind
  have inv := inv_pos_iff.mpr pos
  have endp : ∃ n : Nat, K ≤ (2:R)^n := by
    apply Classical.byContradiction
    intro bad
    let S := fun y : R => y = 0 ∨ ∃ p : Nat, y = (2:R)^p*K⁻¹
    have b : ∀ y, S y → 0 ≤ y ∧ y ≤ 1 := by
      rintro y (rfl|⟨p,rfl⟩)
      · exact ⟨le_refl _,zero_le_one⟩
      have nn := mul_pos (power_pos (show (0:R) < 2 by grind) p) inv
      have w : (2:R)^p < K := by
        by_cases h : K ≤ (2:R)^p
        · exact False.elim (bad ⟨p,h⟩)
        grind
      have u := mul_lt_mul_of_pos_right w inv
      have := Field.inv_mul_cancel (a:=K) (by grind)
      grind
    obtain ⟨s,u,l⟩ := hc S (Or.inl rfl) b
    have q := u _ (show S ((2:R)^0*K⁻¹) from Or.inr ⟨0,rfl⟩)
    rw [Semiring.pow_zero] at q
    have p2 : (0:R) < 2 := by grind
    have t := Field.inv_mul_cancel (a:=(2:R)) (by grind)
    have eq : s*2⁻¹*2 = s := by grind
    have z : s ≤ s*2⁻¹ := by
      apply l
      rintro y (rfl|⟨p,rfl⟩)
      · grind
      have w := u _ (show S ((2:R)^(p+1)*K⁻¹) from Or.inr ⟨p+1,rfl⟩)
      rw [Semiring.pow_succ] at w
      grind
    grind
  obtain ⟨p,hp⟩ := endp
  induction p with
  | zero => exact ⟨0,hp,by rw [Semiring.pow_zero]; grind⟩
  | succ p ih =>
    by_cases e : K ≤ (2:R)^p
    · exact ih e
    exact ⟨p+1,hp,by rw [Semiring.pow_succ]; grind⟩

theorem linearFourth (p : Nat) :
    (2*(p:R)+24)^4 ≤ 331776*(2:R)^p := by
  induction p with
  | zero => rw [Semiring.pow_zero,Semiring.natCast_zero]; grind
  | succ p ih =>
    have q := cast_nn (R:=R) p
    have s := fourth (show (0:R) ≤ 12*(2*((p+1:Nat):R)+24) by rw [Semiring.natCast_succ]; grind)
      (show 12*(2*((p+1:Nat):R)+24) ≤ 13*(2*(p:R)+24) by rw [Semiring.natCast_succ]; grind)
    have := power_pos (show (0:R) < 2 by grind) p
    rw [Semiring.pow_succ (2:R) p]
    grind

theorem absorb (h : n ≤ 2*p+24) (b : (2:R)^p ≤ 2*K) :
    (n:R)^4 ≤ 663552*K := by
  have q := cast_nn (R:=R) (2*p+24-n)
  have ea : (n:R)+((2*p+24-n:Nat):R) = ((2*p+24:Nat):R) := by
    rw [←Semiring.natCast_add, show n+(2*p+24-n)=2*p+24 by omega]
  rw [Semiring.natCast_add,Semiring.natCast_mul] at ea
  have e2 : ((2:Nat):R) = 2 := Semiring.natCast_eq_ofNat 2
  have e24 : ((24:Nat):R) = 24 := Semiring.natCast_eq_ofNat 24
  have t : (n:R) ≤ 2*(p:R)+24 := by grind
  have u := fourth (cast_nn n) t
  have := linearFourth (R:=R) p
  grind

/-- Existing pointwise transfer estimates, actual Rolle and normalized
    moments imply a quartic bound without any O(log K) assumption. -/
theorem small (hc : CompleteUnit R) {m g : Nat → R → R} {L : R}
    (k : 1 ≤ K) (l : 0 ≤ L) (s : L*L ≤ 512000*K)
    (d : Ladder g (n+1)) (e : Ladder m n)
    (sg : ∀ j, j ≤ n+1 → ∀ t, 0 < t → t ≤ b → 0 ≤ g j t)
    (renew : Renewal m g) (hitPos : ∀ t, 0 < t → t ≤ b → 0 < 1-t*g 0 t)
    (jet : LowData m b K c) (tail : SurvivalMoment g n b K c L)
    (roots : Roots (Stationary m) n b x) : (n:R)^4 ≤ 663552*K := by
  obtain ⟨p,lo,hi⟩ := dyadicBracket hc k
  exact absorb (lowCount hc k lo l s d e sg renew hitPos jet tail roots) hi

#print axioms small

end Count
