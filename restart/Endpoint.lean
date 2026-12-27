import Renewal
import Universal
/- Extending the polynomial gap identity to zero restart rate.
   Good controls have bounded first difference quotient from the right.
   This lets us compute the gap using the unreset mean itself. -/
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Mixture
namespace Prescription
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {f g : R → R} {a : R}

def Good (f : R → R) := ∃ u : Fn R, Bdd u ∧ ∀ x, 0 ≤ x → f x = f 0 + x*u x 0

theorem Good.const (x : R) : Good (fun _ => x) :=
  ⟨_,Bdd.const 0,by intros; grind⟩

theorem Good.id : Good (fun x : R => x) :=
  ⟨_,Bdd.const 1,by intros; grind⟩

theorem Good.rewrite (hf : Good f) (h : ∀ x : R, 0 ≤ x → f x = g x) : Good g := by
  obtain ⟨u,bu,uval⟩ := hf
  refine ⟨u,bu,?_⟩
  intro x hx
  rw [← h x hx, ← h 0 (by grind)]
  exact uval x hx

theorem Good.add (hf : Good f) (hg : Good g) : Good (fun x => f x + g x) := by
  obtain ⟨u,bu,uval⟩ := hf
  obtain ⟨v,bv,vval⟩ := hg
  refine ⟨_,bu.add bv,?_⟩
  intro x hx
  dsimp only
  rw [uval x hx,vval x hx]
  grind

theorem Good.neg (hf : Good f) : Good (fun x => -f x) := by
  obtain ⟨u,bu,uval⟩ := hf
  refine ⟨_,bu.neg,?_⟩
  intro x hx
  dsimp only
  rw [uval x hx]
  grind

theorem Good.sub (hf : Good f) (hg : Good g) : Good (fun x => f x - g x) :=
  (hf.add hg.neg).rewrite (by intros; grind)

theorem Good.mul (hf : Good f) (hg : Good g) : Good (fun x => f x*g x) := by
  obtain ⟨u,bu,uval⟩ := hf
  obtain ⟨v,bv,vval⟩ := hg
  have w := (((Bdd.const (f 0)).add (Bdd.time.mul bu)).mul bv).add
    ((Bdd.const (g 0)).mul bu)
  refine ⟨_,w,?_⟩
  intro x hx
  dsimp only
  rw [uval x hx,vval x hx]
  grind

theorem Good.pow (hf : Good f) (d : Nat) : Good (fun x => f x^d) := by
  induction d with
  | zero => simp only [Semiring.pow_zero]; exact Good.const 1
  | succ d ih => simp only [Semiring.pow_succ]; exact ih.mul hf

theorem Good.invplus (ha : 0 < a) : Good (fun x => (x+a)⁻¹) := by
  have hp := inv_pos_iff.mpr ha
  have ia := Field.inv_mul_cancel (show a ≠ 0 by grind)
  have b : Bdd (fun x _ => (x+a)⁻¹) := by
    refine ⟨a⁻¹,hp,?_⟩
    intro x y hx _ _ _
    have u : 0 < x+a := by grind
    have v := inv_pos_iff.mpr u
    have w := mul_nonneg hx (show 0 ≤ a⁻¹ by grind)
    have h : (x+a)⁻¹ ≤ a⁻¹ := by
      by_cases k : (x+a)⁻¹ ≤ a⁻¹
      · exact k
      have j := mul_lt_mul_of_pos_right (show a⁻¹ < (x+a)⁻¹ by grind) u
      have i := Field.inv_mul_cancel (show x+a ≠ 0 by grind)
      grind
    grind
  refine ⟨_,(b.mul (Bdd.const a⁻¹)).neg,?_⟩
  intro x hx
  have j := Field.inv_mul_cancel (show (x+a) ≠ 0 by grind)
  dsimp only
  rw [show 0+a=a by grind]
  grind

theorem Good.zero (hf : Good f) (hz : ∀ x, 0 < x → f x = 0) : f 0 = 0 := by
  obtain ⟨u,⟨B,b,bnd⟩,v⟩ := hf
  have ho := zero_lt_one (R:=R)
  have ip := inv_pos_iff.mpr b
  rcases LinearOrder.trichotomy 0 (f 0) with h|h|h
  · obtain ⟨x,hx,hu,he⟩ := smaller ho (mul_pos h ip)
    have l := (lt_mul_inv_iff_mul_lt _ _ b).mp he
    have z := v x (by grind)
    rw [hz x hx] at z
    have k := mul_le_mul_of_nonneg_left (bnd x 0 (by grind) (by grind) (by grind) (by grind)).1
      (show 0 ≤ x by grind)
    grind
  · exact h.symm
  · obtain ⟨x,hx,hu,he⟩ := smaller ho (mul_pos (show 0 < -f 0 by grind) ip)
    have l := (lt_mul_inv_iff_mul_lt _ _ b).mp he
    have z := v x (by grind)
    rw [hz x hx] at z
    have k := mul_le_mul_of_nonneg_left (bnd x 0 (by grind) (by grind) (by grind) (by grind)).2
      (show 0 ≤ x by grind)
    grind

theorem polynomial {d : Nat} {B : R} (h : Universal.Norm d B f) : Good f := by
  induction d generalizing B f with
  | zero =>
    obtain ⟨x,_,_,e⟩ := h
    exact (Good.const x).rewrite (fun r _ => (e r).symm)
  | succ d ih =>
    obtain ⟨x,c,q,_,_,_,n,e⟩ := h
    exact ((Good.const x).add (Good.id.mul (ih n))).rewrite (fun r _ => (e r).symm)

theorem attemptGood (ha : 0 < a) (ws : List R) (hg : Good g) :
    Good (fun x => steps a x 0 (g x) ws) := by
  have ho := zero_lt_one (R:=R)
  have h2 := Good.invplus (show (0:R)<2 by grind)
  induction ws generalizing g with
  | nil => simp only [steps]; exact Good.const _
  | cons y ys ih =>
    cases ys with
    | nil =>
      have h := ((Good.const 1).add ((Good.const a).mul hg)).mul (Good.invplus ha)
      apply ((Good.const y).mul h).rewrite
      intro x _
      simp only [steps,List.isEmpty_nil,if_true]
      grind
    | cons z zs =>
      let v := fun x => (1+2*g x+x*0)*(2+x)⁻¹
      have hv : Good v := by
        apply (((Good.const 1).add ((Good.const 2).mul hg)).mul h2).rewrite
        intro x _
        unfold v
        rw [show 2+x=x+2 by grind]
        grind
      exact ((Good.const y).mul hv).add (ih hv)

theorem extendGap (ha : 0 < a) {ws : List R} (hs : ws.sum = 1)
    {d : Nat} {p : R → R} {e : R} (hp : Universal.Norm d 3 p)
    (law : ∀ r : R, 0 < r →
      let F := laplace a r (2*(2+r)⁻¹) ws
      let A := (r+a)*(2+r)^d*F
      0 < F ∧ 0 < A ∧ (restartMean r F-1)*A=e*p r) :
    (duration a ws - 1) * (a*2^d) = e*p 0 := by
  let T := fun x => steps a x 0 0 ws
  have ht : Good T := attemptGood ha ws (Good.const 0)
  have hf := (Good.const 1).sub (Good.id.mul ht)
  have hd := (Good.id.add (Good.const a)).mul (((Good.const 2).add Good.id).pow d)
  have g := ((ht.sub hf).mul hd).sub ((Good.const e).mul (polynomial hp))
  have s : T 0 = duration a ws := by
    unfold T
    rw [baseline ha]
    grind
  have h : (T 0 - (1-0*T 0))*((0+a)*(2+0)^d) - e*p 0 = 0 := by
    apply g.zero
    intro r hr
    let F := laplace a r (2*(2+r)⁻¹) ws
    have l := law r hr
    obtain ⟨fp,_,eq⟩ := l
    have fi := Field.inv_mul_cancel (show r*F ≠ 0 by have := mul_pos hr (show 0 < F from fp); grind)
    have ri := Field.inv_mul_cancel (show r ≠ 0 by grind)
    have t : r*T r = 1-F := by
      have j := race ha hr 0 0 ws
      dsimp only at j
      rw [hs] at j
      unfold T F
      grind
    have m : restartMean r F * F = T r := by
      unfold restartMean
      rw [← t]
      grind
    change (restartMean r F - 1) * ((r+a)*(2+r)^d*F) = e*p r at eq
    have q : (T r-F)*((r+a)*(2+r)^d) = e*p r := by
      rw [← m]
      grind
    rw [show 1-r*T r = F by grind,q]
    grind
  rw [s,show 2+(0:R)=2 by grind] at h
  grind
#print axioms extendGap
end Prescription
