import SemigroupSmoothing
import SemigroupC0

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Stopped
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e r s t u v x y z h l B C D X Y K L M α β γ δ ε η τ : R} {i j k n m : Nat}
variable {f g F G S : R → R}
open Short.Vol Short.RI Arbor
variable {W U V H J T Z A A₀ A₁ X₀ X₁ : Arbor.Tree R}
variable {P Q : Nat → Arbor.Tree R}
variable {ρ : R → R} {N : Ultra R}
variable {D₀ : Frame c b d e r W}

theorem lipLimit {X₁:R → R → R}
    (v : N.ev (fun h => Lip L M (X₁ h))) (p : ∀ x,Inside L x → Lim N (fun h => X₁ h x) (F x)) :
    Lip L M F := by
  intro x y i j k
  have l := (p y ⟨le_trans i j,k⟩).sub (p x ⟨i,le_trans j k⟩)
  exact ⟨(Lim.const N _).le l (expand v (fun _ u => (u x y i j k).1)),
    l.le (Lim.const N _) (expand v (fun _ u => (u x y i j k).2))⟩

theorem lipNet {X₁:R → R → R} (hc : CompleteUnit R) (m : 0<M) (l : 0≤L)
    (v : N.ev (fun h => Lip L M (X₁ h))) (p : ∀ x,Inside L x → Lim N (fun h => X₁ h x) (F x))
    (i : 0<ε) : N.ev (fun h => within L ε (pair (-1) (X₁ h) F)) := by
  obtain ⟨τ,r,t⟩ := splitTol i (show (0:R)<3 by grind)
  obtain ⟨δ,k,w⟩ := splitTol r m
  have y := lipLimit v p
  have grid (n:Nat) : N.ev (fun h => ∀ x,Inside L x → x≤(n:R)*δ →
      -ε≤X₁ h x-F x ∧ X₁ h x-F x≤ε) := by
    induction n with
    | zero =>
      apply expand (p 0 ⟨le_refl _,l⟩ ε i)
      intro h a x z u
      rw [show x=0 by have := z.1;grind]
      unfold DiskProof.Close at a;grind
    | succ n ih =>
      let a := (n:R)*δ
      have b : 0≤a := timeNN k n
      by_cases d₁ : a≤L
      · apply expand (both (both v ih) (p a ⟨b,d₁⟩ τ r))
        rintro h ⟨⟨hh,g⟩,o⟩ x z u
        by_cases e : x≤a
        · exact g _ z e
        have q : a≤x := by grind
        have d₂ : x≤a+δ := by unfold a;rw [Semiring.natCast_succ] at u;grind
        have := mul_le_mul_of_nonneg_left (show x-a≤δ by grind) (le_of_lt m)
        have := y a x b q z.2
        have := hh a x b q z.2
        unfold DiskProof.Close at o
        grind
      apply expand ih
      intro h q x z _
      exact q x z (show x≤a by have := z.2;grind)
  have a := (tickAt hc k l).2
  apply expand (grid (tick δ L+1))
  intro h r₁ x z
  have := r₁ x z (by rw [Semiring.natCast_succ];have := z.2;grind)
  unfold pair;grind

theorem Frame.unitLimit (D₀ : Frame c b d e r W) (N:Ultra R) (cp : 0<c)
    (l : 0<t) (i : 0<ε) :
    N.ev (fun h => Close c b d e ε (D₀.seq (unit R) h (tick h t)) (D₀.flow N t (unit R))) := by
  obtain ⟨M,m,k⟩ := D₀.survivalSmooth cp l
  obtain ⟨a,b₁,d₁,e₁⟩ := D₀.net.lengths
  have v := N.small _ k
  have z := D₀.flowLim N t (unitReg c b d e)
  let A := fun h => D₀.seq (unit R) h (tick h t)
  let F := D₀.flow N t (unit R)
  have x := lipNet (N:=N) (F:=F.trunk) (X₁:=fun h => (A h).trunk) D₀.comp m a
    (expand v (fun _ u => u.tr)) (fun x p => z (.trunk x p)) i
  have y := lipNet (N:=N) (F:=F.bridge) (X₁:=fun h => (A h).bridge) D₀.comp m b₁
    (expand v (fun _ u => u.br)) (fun x p => z (.bridge x p)) i
  have u := lipNet (N:=N) (F:=F.back) (X₁:=fun h => (A h).back) D₀.comp m d₁
    (expand v (fun _ u => u.ba)) (fun x p => z (.back x p)) i
  have w := lipNet (N:=N) (F:=F.side) (X₁:=fun h => (A h).side) D₀.comp m e₁
    (expand v (fun _ u => u.si)) (fun x p => z (.side x p)) i
  exact expand (both (both x y) (both u w)) (fun _ g => closed ⟨g.1.1,g.1.2,g.2.1,g.2.2⟩)

theorem Frame.unitStrong (D₀ : Frame c b d e r W) (N:Ultra R) (cp : 0<c)
    (l : 0<t) : Strong c b d e (D₀.flow N t (unit R)) := by
  intro ε p
  obtain ⟨δ,j,k⟩ := splitTol p (show (0:R)<2 by grind)
  obtain ⟨τ,i,w⟩ := splitTol l (show (0:R)<2 by grind)
  have v : N.ev (fun h => h≤τ) := N.small _ ⟨τ,i,fun _ _ u => u⟩
  obtain ⟨h,⟨s,q⟩,b₀⟩ := often (both (both v (D₀.event N (p:=Clock d r) (fun _ u => u)))
    (D₀.unitLimit N cp l j))
  have u := (tickAt D₀.comp q.pos (le_of_lt l)).2
  have h₁ : Strong c b d e (D₀.seq (unit R) h (tick h t)) := by
    generalize tick h t=n at u ⊢
    cases n with
    | zero => grind
    | succ n =>
      obtain ⟨_,a⟩ := D₀.walk _ (unitReg _ _ _ _) h q n
      exact regularStep a
  obtain ⟨V,H,J,t₀,d₀⟩ := h₁ δ j
  exact ⟨V,H,J,t₀,(b₀.flip.chain d₀).weaken (by grind)⟩

end Stopped
