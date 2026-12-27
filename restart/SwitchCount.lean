import SwitchJet
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b x y c e : R} {n k d : Nat}

variable {p q t : P R}

theorem positive (hc : CompleteUnit R) (ef : Expr f) (eu : Expr u)
    (df : Diff f g) (du : Diff u v)
    (pos : ∀ y, 0 ≤ y → 0 < u y) (at0 : 0 < f 0)
    (slope : ∀ y, 0 < y → 0 < Critical.W f g u v y)
    (hx : 0 ≤ x) : 0 < f x := by
  by_cases h : x=0
  · exact h.symm ▸ at0
  have xp : 0 < x := by grind
  let c := f 0/u 0
  let d := f x/u x
  let s := (d-c)/x
  let L := fun z => c+s*z
  have z := pos 0 (le_refl _)
  have i := pos x hx
  have ha : c*u 0=f 0 := Critical.denom z
  have hb : d*u x=f x := Critical.denom i
  have hs : s*x=d-c := Critical.denom xp
  have el : Expr L := (Expr.const _).add ((Expr.const _).mul Expr.id)
  have dl : Diff L (fun _ => s) := by
    apply ((Diff.const c).add ((Diff.const s).mul Diff.id)).eq
    intro; grind
  obtain ⟨y,yl,yu,w⟩ := Critical.rolle hc xp (ef.sub (el.mul eu)) eu
    (df.sub (dl.mul du)) du (fun _ l _ => pos _ l)
    (by unfold L; grind) (by unfold L; rw [hs]; grind)
  have a := slope y yl
  have sp : 0 < s := by
    apply (mul_lt_mul_iff_of_pos_right (mul_pos (pos _ (le_of_lt yl)) (pos _ (le_of_lt yl)))).mp
    unfold Critical.W at *; grind
  have cp : 0 < c := by apply (mul_lt_mul_iff_of_pos_right z).mp; grind
  have dp : 0 < d := by have := mul_pos sp xp; grind
  rw [←hb]; exact mul_pos dp i

theorem Newton.pos (hc : CompleteUnit R)
    (hq : Form true (n+1) q.val) (ht : Form false (n+2) t.val)
    (h : Newton (n+1) q t) (hx : 0 ≤ x) : 0 < (t.wr q).val x := by
  induction n generalizing q t x with
  | zero =>
    obtain ⟨a,e⟩ := hq.const
    obtain ⟨b,d⟩ := (ht.deriv t.diff).const
    have g := (hq.deriv q.diff).zeroDegree
    have v := (show 0 < (t.wr q).val 0 from h.1)
    simp only [P.wr,Critical.W,g,e,d] at v ⊢
    grind
  | succ n ih =>
    have z := hq.deriv q.diff
    have p : ∀ x, 0 ≤ x → 0 < q.der.val x := fun x l => (z.sign x l).2 (by omega)
    apply positive hc (t.wr q).poly q.der.poly (t.wrDiff q) q.der.diff p h.1 _ hx
    intro y yl
    rw [P.link]
    exact mul_pos ((hq.sign _ (le_of_lt yl)).2 (by omega))
      (ih z (ht.deriv t.diff) h.2 (le_of_lt yl))

theorem inflections (hc : CompleteUnit R)
    (hp : Form false (d+1) p.val) (hq : Form true (d+1) q.val)
    (ht : Form false (d+2) t.val) (h : Newton (d+1) q t)
    (nz : ∃ x, 0 ≤ x ∧ (p.triple q t).val x ≠ 0)
    (sel : Zeros (p.triple q t).val (Nonneg R) n) : n < d := by
  induction d generalizing p q t n with
  | zero =>
    have a := (hp.deriv p.diff).zeroDegree
    have b := (hq.deriv q.diff).zeroDegree
    have c : p.der.der.val = fun _ => 0 := by
      have u := p.der.diff
      rw [a] at u
      exact funext (u.unique (Diff.const _))
    have f : q.der.der.val = fun _ => 0 := by
      have u := q.der.diff
      rw [b] at u
      exact funext (u.unique (Diff.const _))
    obtain ⟨x,_,ne⟩ := nz
    exfalso; apply ne
    simp only [P.triple,a,b,c,f]; grind
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hp1 := hp.deriv p.diff
      have hq1 := hq.deriv q.diff
      have ht1 := ht.deriv t.diff
      obtain ⟨df,ed,dd⟩ := (t.der.wr q.der).poly.diff
      have e := funext (dd.unique (t.der.wrDiff q.der))
      subst df
      obtain ⟨roll,imp⟩ := descend hc (p.triple q t).poly (p.der.triple q.der t.der).poly
        (p.tripleDiff q t) (t.der.wr q.der).poly ed dd (t.wr q).poly
        (fun _ l => Newton.pos hc hq1 ht1 h.2 l)
        (fun _ l => Newton.pos hc hq ht h l) (p.tripleLink q t)
      obtain ⟨tail,w⟩ := reduce roll sel
      have := ih hp1 hq1 ht1 h.2 (imp nz w) tail
      omega
#print axioms Newton.pos
#print axioms inflections
end Switch
