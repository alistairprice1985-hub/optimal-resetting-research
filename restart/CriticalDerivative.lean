import CriticalLocal
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered
namespace Critical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b : R}


/-- Epsilon-delta derivative on the ambient ordered field. -/
def HasDerivative (F : R → R) (x D : R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧ ∀ h : R, -δ < h → h < δ → h ≠ 0 →
    D-ε < (F (x+h)-F x)/h ∧ (F (x+h)-F x)/h < D+ε

theorem close {A B : R} (pos : 0 < B) {N D : Fn R} (bn : Bdd N) (bd : Bdd D)
    (ε : R) (he : 0 < ε) :
    ∃ d : R, 0 < d ∧ ∀ h z : R, -d < h → h < d → 0 < B+h*D 0 h →
      z*(B+h*D 0 h) = A+h*N 0 h → A/B-ε < z ∧ z < A/B+ε := by
  let l := A/B-ε
  let w := A/B+ε
  have h := denom (x:=A) pos
  have p := mul_pos he pos
  have pl : 0 < A-l*B := by unfold l; grind
  have pw : 0 < w*B-A := by unfold w; grind
  obtain ⟨s,hs,es⟩ := keepsign pl (t:=0) (by grind) zero_le_one
    (bn.add ((Bdd.const l).mul bd).neg)
  obtain ⟨t,ht,et⟩ := keepsign pw (t:=0) (by grind) zero_le_one
    (((Bdd.const w).mul bd).add bn.neg)
  obtain ⟨d,hd,h1,h2⟩ := smaller hs ht
  refine ⟨d,hd,?_⟩
  intro x z hx hy b e
  have lo := es x (by grind) (by grind)
  have hi := et x (by grind) (by grind)
  change l < z ∧ z < w
  constructor
  · apply (mul_lt_mul_iff_of_pos_right b).mp; rw [e]; grind
  · apply (mul_lt_mul_iff_of_pos_right b).mp; rw [e]; grind

theorem slope (df : Diff f g) (du : Diff u v) (x : R) (pos : 0 < u x) :
    HasDerivative (fun y => f y/u y) x (W f g u v x / (u x*u x)) := by
  obtain ⟨a,ha,A⟩ := df x
  obtain ⟨b,hb,B⟩ := du x
  have denB := ((Bdd.const (v x)).add (Bdd.rate.mul hb)).mul (Bdd.const (u x))
  have numB := (ha.mul (Bdd.const (u x))).add (hb.mul (Bdd.const (f x))).neg
  obtain ⟨d,hd,pd⟩ := keepsign pos (t:=0) (by grind) zero_le_one
    ((Bdd.const (v x)).add (Bdd.rate.mul hb))
  intro ε he
  obtain ⟨s,hs,k⟩ := close (A:=W f g u v x) (mul_pos pos pos) numB denB ε he
  obtain ⟨δ,hδ,h1,h2⟩ := smaller hd hs
  refine ⟨δ,hδ,?_⟩
  intro h l r ne
  have q := pd h (by grind) (by grind)
  have pos' : 0 < u (x+h) := by rw [B]; exact q
  have hden : u x*u x+h*((v x+h*b 0 h)*u x) = u (x+h)*u x := by rw [B]; grind
  apply k h _ (by grind) (by grind)
  · rw [hden]; exact mul_pos pos' pos
  dsimp only
  rw [hden]
  let z := f (x+h)/u (x+h) - f x/u x
  have zh : z/h*h = z := by
    rw [Field.div_eq_mul_inv]; have := Field.inv_mul_cancel ne; grind
  have p1 : z*(u (x+h)*u x) = f (x+h)*u x - f x*u (x+h) := by
    unfold z
    calc
      _ = (f (x+h)/u (x+h)*u (x+h))*u x - (f x/u x*u x)*u (x+h) := by grind
      _ = _ := by rw [denom pos',denom pos]
  change z/h * (u (x+h)*u x) = _
  have e : h*(z/h * (u (x+h)*u x)) =
      h*(W f g u v x + h*(a 0 h * u x + -(b 0 h * f x))) := by
    calc
      _ = (z/h*h)*(u (x+h)*u x) := by grind
      _ = _ := by rw [zh,p1,A,B]; unfold W; grind
  have := Minimal.cancel ne (b:= z/h * (u (x+h)*u x) -
      (W f g u v x + h*(a 0 h * u x + -(b 0 h * f x)))) (by grind)
  grind
#print axioms slope

theorem numeratorMult {k : Nat} (hu : Expr u) (ha : u a ≠ 0)
    (m : Mult (fun x => f x/u x) a k) : Mult f a k := by
  obtain ⟨l,h,el,eh,ne,e⟩ := m
  refine ⟨_,_,el.mul hu,(eh.mul hu).mul hu,fun z => ha (Minimal.cancel ne z),?_⟩
  intro x
  by_cases z : u x = 0
  · rw [z]; grind
  have id : f x/u x*u x = f x := by
    rw [Field.div_eq_mul_inv]; have := Field.inv_mul_cancel z; grind
  calc
    _ = (l x*(f x/u x))*u x*u x := by
      rw [show l x*(f x/u x)*u x = l x*(f x/u x*u x) by grind,id]; grind
    _ = _ := by rw [e x]; grind

theorem numeratorZeros {n : Nat} {P : R → Prop} (hu : Expr u)
    (pos : ∀ x, 0 ≤ x → u x ≠ 0)
    (sel : Zeros (fun x => f x/u x) P n) (low : ∀ x, P x → 0 ≤ x) :
    Zeros f P n := by
  induction sel with
  | nil => exact Zeros.nil _
  | @next _ x k m l ord _ ih =>
    have p := low x l
    exact Zeros.next l (numeratorMult hu (pos x p) ord) (ih (by intros; grind))

/-- The rational quotient has an epsilon-delta derivative at every
    nonnegative point. Every finite selection of its nonnegative critical
    points, with polynomial factor multiplicities, has size at most d-1.
    No derivative formula or Rolle's theorem is assumed. -/
theorem derivativeCount (hc : CompleteUnit R) {d : Nat}
    (hf : Minimal.Series (d+1) f) (hu : Form true (d+1) u)
    (nc : ∃ x, 0 < x ∧ f x/u x ≠ f 0/u 0) :
    ∃ D : R → R, (∀ x, 0 ≤ x → HasDerivative (fun y => f y/u y) x (D x)) ∧
      ∀ n, Zeros D (Nonneg R) n → n+1 ≤ d := by
  obtain ⟨g,_,df⟩ := (Form.general hf).expr.diff
  obtain ⟨v,_,du⟩ := hu.expr.diff
  have pos : ∀ x, 0 ≤ x → 0 < u x := fun x h => (hu.sign x h).2 (by omega)
  refine ⟨fun x => W f g u v x/(u x*u x),fun x hx => slope df du x (pos x hx),?_⟩
  intro n sel
  apply criticalPoints hc hf hu df du nc
  have nz : ∀ x, 0 ≤ x → u x*u x ≠ 0 := by
    intro x hx
    have := mul_pos (pos x hx) (pos x hx)
    grind
  exact numeratorZeros (hu.expr.mul hu.expr) nz sel (fun _ h => h)

#print axioms derivativeCount
end Critical
