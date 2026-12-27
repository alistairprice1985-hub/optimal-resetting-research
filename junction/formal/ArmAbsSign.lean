import ArmAbsRec
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace ArmAbs
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}

def NoFour (U:Nat → R) :=
  ∀ i j k n:Nat,i<j → j<k → k<n → 0≤U i → U j≤0 → 0≤U k → U n≤0 → False

theorem fall (i₀:i<j) (p : 0≤x) (l:0≤U i) (r:U j≤0) :
    ∃ k,i≤k ∧ k<j ∧ jump x U k≤0 := by
  apply Classical.byContradiction
  intro h
  have a (k:Nat) (b:i<k) (d:k≤j) : 0<U k := by
    induction k with
    | zero => omega
    | succ k ih =>
      have e : 0≤U k := by
        by_cases w:i=k
        · rw [←w];exact l
        exact le_of_lt (ih (by omega) (by omega))
      have z : 0<jump x U k := by
        by_cases t:jump x U k≤0
        · exact False.elim (h ⟨k,by omega,by omega,t⟩)
        grind
      rw [jump] at z
      have := mul_nonneg p e;grind
  have := a _ i₀ (le_refl _);grind

theorem rise (i₀:i<j) (p : 0≤x) (l:U i≤0) (r:0≤U j) :
    ∃ k,i≤k ∧ k<j ∧ 0≤jump x U k := by
  obtain ⟨k,a,b,c⟩ := fall (U:=fun j=> -U j) i₀ p (by grind) (by grind)
  rw [jump] at c
  exact ⟨k,a,b,by rw [jump];grind⟩

def Data.inc (d:Data f) := wg (norm d.a) (norm (den d.q d.p))

theorem Data.noFour (d:Data f) (hc:CompleteUnit R) : NoFour d.inc := by
  intro i j k n a b c l u v w
  let T := jump (d.q^2) (jump (d.p^2) (norm d.a))
  have z : 0≤d.p^2*d.q^2 := mul_nonneg sq_nonneg sq_nonneg
  obtain ⟨r,ir,rj,α⟩ := fall a z l u
  obtain ⟨s,js,sk,β⟩ := rise b z u v
  obtain ⟨t,kt,tn,γ⟩ := fall c z v w
  unfold Data.inc at α β γ
  rw [recurrence] at α β γ
  have neg (x:R) (i:Nat) (h:x*norm (den d.q d.p) i≤0) : x≤0 :=
    (mul_le_mul_iff_of_pos_right (d.nbp i)).mp (by rw [Semiring.zero_mul];exact h)
  have pos : 0≤T s := (mul_le_mul_iff_of_pos_right (d.nbp (s+1))).mp
    (by rw [Semiring.zero_mul];exact β)
  obtain ⟨x,rx,xs,e⟩ := rise (show r<s by omega) (sq_nonneg (a:=d.p)) (neg _ _ α) pos
  obtain ⟨y,sy,yt,h⟩ := fall (show s<t by omega) (sq_nonneg (a:=d.p)) pos (neg _ _ γ)
  obtain ⟨a,_,_,q⟩ := fall (show x<y by omega) (sq_nonneg (a:=d.q)) e h
  exact not_lt_of_ge q (d.recPos hc a)

theorem NoFour.stable (h:NoFour U) :
    ∃ k,(∀ i,k≤i → 0<U i) ∨ (∀ i,k≤i → U i<0) := by
  apply Classical.byContradiction
  intro bad
  have a (k:Nat) : ∃ i,k≤i ∧ 0≤U i := by
    apply Classical.byContradiction;intro e
    refine bad ⟨k,Or.inr ?_⟩
    intro i l
    by_cases q:0≤U i
    · exact False.elim (e ⟨i,l,q⟩)
    grind
  have b (k:Nat) : ∃ i,k≤i ∧ U i≤0 := by
    apply Classical.byContradiction;intro e
    refine bad ⟨k,Or.inl ?_⟩
    intro i l
    by_cases q:U i≤0
    · exact False.elim (e ⟨i,l,q⟩)
    grind
  obtain ⟨i,_,u⟩ := a 0
  obtain ⟨j,x,v⟩ := b (i+1)
  obtain ⟨l,y,w⟩ := a (j+1)
  obtain ⟨n,z,e⟩ := b (l+1)
  exact h i j l n x y z u v w e
end ArmAbs
