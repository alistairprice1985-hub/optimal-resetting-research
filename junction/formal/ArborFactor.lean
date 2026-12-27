import ArborForward
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
namespace Arbor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {m C₀ B₀ D₀ E₀ : Matrix R} {W : Tree R}

theorem Basis.loadNN (p : Basis L s ρ m) : 0≤load m :=
  mul_nonneg p.signs.2.2.1 (le_of_lt (inv_pos_iff.mpr (by have := p.signs.2.2.2; grind)))

theorem Basis.rise (p : Basis L s ρ m) (hc : CompleteUnit R) (h : Density L ρ)
    (hs : 0<s) (hl : 0<L) : 1<m.D := by
  obtain ⟨S,D,q,v,w,x,y⟩ := p.second
  have t : Edge L S D := by
    refine ⟨p.len,q.value,_,s,q.deriv,hs,?_⟩
    intro z iz f
    have := mul_nonneg (mul_nonneg (le_of_lt hs) (show 0≤ρ z-1 by have := h.floor _ iz; grind))
      (show 0≤ -S z by grind)
    grind
  have nn : Nonneg L S := (t.start hc (by
    rw [x]; intro k; have := p.signs.2.1; grind)).2 (by rw [v]; exact le_refl _)
  have mono : ∀ x y, 0≤x → x≤y → y≤L → D x≤D y := by
    intro x y l r t
    have := down q.deriv hc l r t (a:=0) (fun z i j => by
      have k : Inside L z := ⟨le_trans l i,le_trans j t⟩
      exact mul_nonneg (mul_nonneg (le_of_lt hs) (le_trans zero_le_one (h.floor _ k))) (nn _ k))
    grind
  have low : ∀ x, Inside L x → x≤S x := by
    intro x k
    have := down q.value hc (le_refl _) k.1 k.2 (a:=1) (fun z i j =>
      by have := mono 0 z (le_refl _) i (le_trans j k.2); grind)
    grind
  obtain ⟨a,z,g,_⟩ := smaller hl hl
  have j := down q.deriv hc (le_of_lt z) (le_of_lt g) (le_refl _) (a:=s*a)
    (fun t i k => by
      have n : Inside L t := ⟨le_trans (le_of_lt z) i,k⟩
      have e := mul_le_mul_of_nonneg_left (h.floor _ n) (le_of_lt hs)
      exact YLow.product (le_of_lt hs) (le_of_lt z) (by grind) (le_trans i (low _ n)))
  have := mono 0 a (le_refl _) (le_of_lt z) (le_of_lt g)
  have := mul_pos (show 0<L-a by grind) (mul_pos hs z)
  grind

theorem Four.more (p : Four c b d e s W C₀ B₀ D₀ E₀) (hc : CompleteUnit R)
    (h : Network c b d e W) (hs : 0<s) (hl : 0<c) : 1<factor C₀ B₀ D₀ E₀ := by
  have i := p.trunk.rise hc h.trunk hs hl
  obtain ⟨a,x,y,z⟩ := p.bridge.signs
  have v := p.back.loadNN
  have j := mul_nonneg x v
  have k : 1≤B₀.D+B₀.S*load D₀ := by grind
  have q := le_trans zero_le_one k
  have l := mul_le_mul_of_nonneg_left k (show 0≤C₀.D by grind)
  have t := mul_nonneg a v
  have u := mul_nonneg p.side.loadNN q
  have := mul_nonneg p.trunk.signs.2.1
    (show 0≤B₀.E+B₀.C*load D₀+load E₀*(B₀.D+B₀.S*load D₀) by grind)
  unfold factor
  grind

theorem positive {m : Nat → R → R} (p : Physical c b d e W m) (hc : CompleteUnit R)
    (h : Network c b d e W) (hs : 0<s) (hl : 0<c) : 0<m 0 s := by
  obtain ⟨C,B,D,E,a,y⟩ := p s hs
  have := a.more hc h hs hl
  apply (mul_lt_mul_iff_of_pos_left hs).mp
  grind

#print axioms positive

end Arbor
