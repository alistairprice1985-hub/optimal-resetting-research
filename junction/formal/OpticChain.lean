import OpticPhase
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Short.Vol Short.RI Correct.Barrier
variable {F f G σ : R → R}
theorem repair (hc : CompleteUnit R) (p : Pr L F f) (v : Reg L G)
    (e : ∀ t,0<t → t<L → f t=G t) : Pr L F G := by
  refine ⟨v,?_⟩
  intro x hx
  have z := p.delta (Pr.primitive v hc) hc (le_refl _) hx.1 hx.2
    (fun t i j => e _ i (lt_of_lt_of_le j hx.2))
  rw [v.zero hc (le_trans hx.1 hx.2)] at z;grind

theorem chain (hc : CompleteUnit R) (p : Pr s F f) (v : BV s f)
    (q : Pr L G σ) (o : Nonneg L σ) (a : G 0=0) (b : G L=s) :
    Pr L (fun t => F (G t)) (fun t => σ t*f (G t)) := by
  obtain ⟨K,k,h⟩ := q.ok.bound
  obtain ⟨M,m⟩ := v
  have inc (x y : R) (i : 0≤x) (j : x≤y) (l : y≤L) : G x≤G y :=
    rise hc q i j l (fun t x0 y0 => o _ ⟨le_trans i x0,le_trans y0 l⟩)
  have image (t : R) (h : Inside L t) : Inside s (G t) := by
    have := inc _ _ (le_refl _) h.1 h.2
    have := inc _ _ h.1 h.2 (le_refl _)
    constructor <;> grind
  have r : Reg L (fun t => σ t*f (G t)) := by
    have w : BV L (fun t => f (G t)) :=
      ⟨fun t => M (G t),fun a b i j l => m _ _ (image _ ⟨i,le_trans j l⟩).1 (inc _ _ i j l)
        (image _ ⟨le_trans i j,l⟩).2⟩
    exact q.ok.mul (ofBV w)
  let J := I (fun t => σ t*f (G t))
  have t : Pr L J (fun t => σ t*f (G t)) := Pr.primitive r hc
  refine ⟨r,?_⟩
  intro X hx
  let D := fun t => 2*K*M (G t)
  let H := fun t => F (G t)-J t
  have bounds (x y : R) (i : 0≤x) (j : x≤y) (l : y≤X) :
      D x≤D y ∧ H x-H y≤(y-x)*(D y-D x) ∧ H y-H x≤(y-x)*(D y-D x) := by
    have ly := le_trans l hx.2
    have xi := (image x ⟨i,le_trans j ly⟩).1
    have yi := (image y ⟨le_trans i j,ly⟩).2
    have gi := inc x y i j ly
    have mi := m.inc xi gi yi
    let d := M (G y)-M (G x)
    have w (u : R) (v : G x≤u) (z : u≤G y) :
        f (G x)-d ≤ f u ∧ f u ≤ f (G x)+d := by
      have := m _ _ xi v (le_trans z yi)
      have := m.inc (le_trans xi v) z yi
      unfold d;grind
    have l0 := p.increment hc xi gi yi w
    have s0 := (q.scale hc (f (G x)-d)).compare t hc i j ly (by
      intro v e0 e1
      have u := w (G v) (inc _ _ i e0 (le_trans e1 ly)) (inc _ _ (le_trans i e0) e1 ly)
      have := mul_le_mul_of_nonneg_left u.1 (o _ ⟨le_trans i e0,le_trans e1 ly⟩)
      grind)
    have s1 := t.compare (q.scale hc (f (G x)+d)) hc i j ly (by
      intro v e0 e1
      have u := w (G v) (inc _ _ i e0 (le_trans e1 ly)) (inc _ _ (le_trans i e0) e1 ly)
      have := mul_le_mul_of_nonneg_left u.2 (o _ ⟨le_trans i e0,le_trans e1 ly⟩)
      grind)
    have s2 := mul_le_mul_of_nonneg_right (q.lip hc h i j ly).2 (show 0≤d by unfold d;grind)
    have := mul_le_mul_of_nonneg_left mi (le_of_lt k)
    unfold d at l0 s0 s1 s2
    unfold D H;grind
  have incD := fun i j l o r => (bounds i j l o r).1
  have g0 := patchVariation (g:=H) hc hx.1 incD (fun i j l o r => (bounds i j l o r).2.1)
  have g1 := patchVariation (g:=fun t => -H t) hc hx.1 incD (by
    intro i j l o r
    have := (bounds i j l o r).2.2
    grind)
  have z : J 0=0 := r.zero hc (le_trans hx.1 hx.2)
  change F (G X)=F (G 0)+J X
  unfold H at g0 g1
  grind
#print axioms chain
end Optical
