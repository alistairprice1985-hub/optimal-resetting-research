import RadiantBasic

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Vol Short.RI Short.Taylor Moments Clear ArmAbs
namespace Radiant
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w K L X Y p q : R} {i j n : Nat}
variable {E f g A B : R → R} {α β : Nat → R}

open YLow

theorem floorCoeff (k : Kernel L) (n : Nat) :
    Below L (mono (2*n)) (Vol.scale (Tower.fac (2*n)) (iter k.op (mono 0) n)) := by
  induction n with
  | zero =>
    intro x _
    unfold Vol.scale
    rw [show 2*0=0 by omega,iter,Tower.fac];grind
  | succ n ih =>
    have r := Vol.double (k:=k) (admissible (k.op.poly 0) n)
      (Vol.nn (k.op.poly 0) (powerNN L 0) n) (le_of_lt (Tower.pos _)) ih
    rw [show 2*(n+1)=2*n+2 by omega,Tower.fac,Tower.fac]
    exact r

theorem basePos (k : Kernel (1:R)) (n : Nat) : 0<coeff k.op (mono 0) 1 n := by
  have l := floorCoeff k n 1 (endpoint zero_le_one)
  unfold Vol.scale mono at l
  rw [Semiring.one_pow] at l
  have j := Tower.pos (R:=R) (2*n)
  apply (mul_lt_mul_iff_of_pos_left j).mp
  unfold coeff mono
  grind

variable {C₀ S₀ X₀ Y₀ : R → R → R} {P T V W : R → Jet R}
variable {k : Kernel (1:R)} {l : Kernel c}

theorem pairExp (hc : CompleteUnit R) {k₀ : Kernel L} (p₀ : Pair k₀ C₀ S₀) (hx : Inside L x) :
    Expansion (coeff k₀.op (mono 0) x) (fun z => C₀ (z^2) x) ∧
    Expansion (coeff k₀.op (mono 1) x) (fun z => S₀ (z^2) x) :=
  ⟨⟨p₀.cos.entire hx,fun _ _ => p₀.cos.represent hc p₀.cos hx _ sq_nonneg⟩,
    ⟨p₀.sin.entire hx,fun _ _ => p₀.sin.represent hc p₀.cos hx _ sq_nonneg⟩⟩

theorem path (hc : CompleteUnit R) (p₀ : Path b c k l C₀ S₀ X₀ Y₀)
    (d : Matches b c C₀ S₀ Y₀ P T V W) :
    ∃ α β γ δ : Nat → R, (∀ i, 0<α i) ∧
      Expansion α (fun z => (P (z^2)).v) ∧ Expansion β (fun z => (T (z^2)).v) ∧
      Expansion γ (fun z => (V (z^2)).v) ∧ Expansion δ (fun z => (W (z^2)).v) := by
  obtain ⟨r,t⟩ := pairExp hc p₀.full (endpoint zero_le_one)
  obtain ⟨s,u⟩ := pairExp hc p₀.full (x:=b) ⟨p₀.first,by have := p₀.length;have := p₀.last;grind⟩
  have v₀ := (pairExp hc p₀.suffix (endpoint (le_of_lt p₀.last))).2
  have v := Radiant.product hc s v₀
  have w := Radiant.product hc u v₀
  obtain ⟨F,m,q₀⟩ := r.shifted hc
  refine ⟨_,_,_,_,fun i => basePos k (i+1),⟨r.entire.offset,?_⟩,⟨t.entire,?_⟩,⟨v.entire,?_⟩,⟨w.entire,?_⟩⟩
  · intro z hz
    have h := q₀ z hz
    rw [cosInit,(d.identify _ sq_nonneg).1] at h
    have a := power_pos hz 2
    have j : (P (z^2)).v = F (z^2) :=
      le_antisymm ((mul_le_mul_iff_of_pos_left a).mp (by grind))
        ((mul_le_mul_iff_of_pos_left a).mp (by grind))
    rw [j]
    exact m _ sq_nonneg
  · intro z hz
    rw [←(d.identify _ sq_nonneg).2.1]
    exact t.sum _ hz
  · intro z hz
    rw [(d.identify _ sq_nonneg).2.2.1]
    exact v.sum _ hz
  intro z hz
  rw [(d.identify _ sq_nonneg).2.2.2]
  exact w.sum _ hz

end Radiant

