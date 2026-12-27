import Upper
open Std Lean.Grind Lean.Grind.OrderedRing
namespace Upper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {n m : Nat} {p q dp dq : Fn R}

/-- The least upper bound property only on the unit interval. -/
def CompleteUnit (R : Type) [Field R] [LE R] [LT R] :=
  ∀ S : R → Prop, S 0 → (∀ x, S x → 0 ≤ x ∧ x ≤ 1) →
   ∃ s : R, (∀ x, S x → x ≤ s) ∧ (∀ y, (∀ x, S x → x ≤ y) → s ≤ y)

def Attains (M : R → R) := ∃ x, 0 ≤ x ∧ x ≤ 1 ∧ ∀ y, 0 ≤ y → y ≤ 1 → M x ≤ M y

def Beats (M : R → R) (x : R) := 0 ≤ x ∧ x ≤ 1 ∧
  ∃ y, 0 ≤ y ∧ y ≤ 1 ∧ ∀ z, 0 ≤ z → z ≤ x → M y < M z

/-- Compactness by extending the interval on which a single competitor
    beats all values. No minimum or compactness hypothesis on M. -/
theorem extreme (hc : CompleteUnit R) (M : R → R)
    (op : ∀ x y, 0 ≤ x → x ≤ 1 → M y < M x →
       ∃ d : R, 0 < d ∧ ∀ z, 0 ≤ z → z ≤ 1 → x-d < z → z < x+d → M y < M z) :
    Attains M := by
  apply Classical.byContradiction
  intro bad
  have better : ∀ x, 0 ≤ x → x ≤ 1 → ∃ y, 0 ≤ y ∧ y ≤ 1 ∧ M y < M x := by
    intro x hx h1
    apply Classical.byContradiction
    intro hn
    apply bad
    refine ⟨x,hx,h1,?_⟩
    intro y a b
    by_cases e : M y < M x
    · exact False.elim (hn ⟨y,a,b,e⟩)
    grind
  have ho := zero_lt_one (R:=R)
  have start : Beats M 0 := by
    obtain ⟨y,ha,hb,h⟩ := better 0 (by grind) (by grind)
    exact ⟨by grind, by grind,y,ha,hb,by intros; grind⟩
  obtain ⟨s,ub,lub⟩ := hc (Beats M) start (fun _ h => ⟨h.1,h.2.1⟩)
  have hs := ub 0 start
  have hs' := lub 1 (fun _ h => h.2.1)
  obtain ⟨y,ha,hb,h⟩ := better s hs hs'
  obtain ⟨d,hd,j⟩ := op s y hs hs' h
  have cut : ∃ x, Beats M x ∧ s-d < x := by
    apply Classical.byContradiction
    intro hn
    have hn' : ∀ x, Beats M x → x ≤ s-d := by
      intro x hx
      by_cases k : s-d < x
      · exact False.elim (hn ⟨x,hx,k⟩)
      grind
    have := lub (s-d) hn'
    grind
  obtain ⟨x,⟨_,_,w,wa,wb,f⟩,hx⟩ := cut
  have both : ∃ v, 0 ≤ v ∧ v ≤ 1 ∧ M v ≤ M y ∧ M v ≤ M w := by
    by_cases c : M y ≤ M w
    · exact ⟨y,ha,hb,by grind,c⟩
    exact ⟨w,wa,wb,by grind,by grind⟩
  obtain ⟨v,va,vb,vy,vw⟩ := both
  have span : ∀ z, 0 ≤ z → z ≤ 1 → z < s+d → M v < M z := by
    intro z a b c
    by_cases k : z ≤ x
    · have := f z a k; grind
    have := j z a b (by grind) c
    grind
  have last : s < 1 := by
    by_cases k : s < 1
    · exact k
    have := span v va vb (by grind)
    grind
  obtain ⟨e,he,ed,es⟩ := smaller hd (show 0 < 1-s by grind)
  have ext : Beats M (s+e) := by
    refine ⟨by grind, by grind,v,va,vb,?_⟩
    intro z a b
    exact span z a (by grind) (by grind)
  have := ub _ ext
  grind

open Field.IsOrdered
/-- A positive constant perturbed by h times a bounded function keeps its sign. -/
theorem keepsign {c t : R} (hc : 0 < c) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : Bdd p) : ∃ d : R, 0 < d ∧ ∀ x, -d < x → x < d → 0 < c+x*p t x := by
  obtain ⟨B,hb,b⟩ := h
  have ho := zero_lt_one (R:=R)
  obtain ⟨d,hd,ds,db⟩ := smaller ho (mul_pos hc (inv_pos_iff.mpr hb))
  have sm := (lt_mul_inv_iff_mul_lt _ _ hb).mp db
  refine ⟨d,hd,?_⟩
  intro x hx hx'
  obtain ⟨a,b'⟩ := b t x ht ht' (by grind) (by grind)
  by_cases k : 0 ≤ x
  · have := mul_le_mul_of_nonneg_left a k
    have := mul_lt_mul_of_pos_right hx' hb
    grind
  · have := mul_le_mul_of_nonpos_left b' (show x ≤ 0 by grind)
    have := mul_lt_mul_of_pos_right hx hb
    grind

theorem polyCompact (hc : CompleteUnit R) (hp : Poly n p dp) (hq : Poly m q dq)
    {t : R} (ht : 0 ≤ t) (ht' : t ≤ 1) (M : R → R)
    (pos : ∀ x, 0 ≤ x → 0 < q t x)
    (eq : ∀ x, 0 ≤ x → q t x*(M x-M 0) = p t x) : Attains M := by
  apply extreme hc M
  intro x y hx hx' h
  have ho := zero_lt_one (R:=R)
  obtain ⟨u,bu,eu⟩ := expansion hp (r:=x) (by grind) hx'
  obtain ⟨v,bv,ev⟩ := expansion hq (r:=x) (by grind) hx'
  let b := M y - M 0
  have c : 0 < p t x - q t x*b := by
    have := mul_pos (pos x hx) (show 0 < M x - M y by grind)
    have := eq x hx
    unfold b
    grind
  have bp := (Bdd.const (dp t x)).add (Bdd.rate.mul bu)
  have bq := (Bdd.const (dq t x)).add (Bdd.rate.mul bv)
  obtain ⟨d,hd,sd⟩ := keepsign c ht ht' (bp.add ((bq.mul (Bdd.const b)).neg))
  refine ⟨d,hd,?_⟩
  intro z a _ l r
  have w := sd (z-x) (by grind) (by grind)
  have f := eu t (z-x)
  have g := ev t (z-x)
  rw [show x+(z-x)=z by grind] at f g
  have j := eq z a
  by_cases hz : M y < M z
  · exact hz
  have k := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ q t z by have := pos z a; grind)
    (show M z - M y ≤ 0 by grind)
  unfold b at w
  have wz : 0 < p t z - q t z*(M y - M 0) := by
    rw [f,g]
    grind
  rw [← j] at wz
  grind
#print axioms polyCompact
end Upper
