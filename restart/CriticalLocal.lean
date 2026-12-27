import Critical
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered
namespace Critical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b : R}

variable {d n : Nat}

/-- Local maximum of the reciprocal mean on the nonnegative axis. -/
def Peak (f u : R → R) (x : R) : Prop :=
  ∃ ε : R, 0 < ε ∧ ∀ y, 0 ≤ y → x-ε < y → y < x+ε → f y/u y ≤ f x/u x

theorem peakZero (df : Diff f g) (du : Diff u v)
    (pos : ∀ x, 0 ≤ x → 0 < u x) (ha : 0 < a) (h : Peak f u a) :
    W f g u v a = 0 := by
  obtain ⟨δ,hδ,k⟩ := h
  obtain ⟨d,hd,h1,h2⟩ := smaller ha hδ
  have z := localZero ((Diff.const 0).sub df) du
    (x:=a) (a:=a-d) (b:=a+d) (by grind) (by grind)
    (fun y l _ => pos y (by grind)) (by
      intro y lo hi
      have m := k y (by grind) (by grind) (by grind)
      rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv] at m ⊢
      grind)
  unfold W at *
  grind

theorem between (hc : CompleteUnit R) (ef : Expr f) (eu : Expr u)
    (df : Diff f g) (du : Diff u v) (pos : ∀ x, 0 ≤ x → 0 < u x)
    (ha : 0 ≤ a) (ab : a < b) (l : Peak f u a) (r : Peak f u b) :
    ∃ x, a < x ∧ x < b ∧ W f g u v x = 0 := by
  have p : ∀ y, a ≤ y → y ≤ b → 0 < u y := fun y k _ => pos y (by grind)
  obtain ⟨y,hy,hb,k⟩ := attain hc ab ef eu p
  have x : ∃ x, a < x ∧ x < b ∧ f x/u x ≤ f y/u y := by
    by_cases s : a = y
    · obtain ⟨d,hd,e⟩ := l
      obtain ⟨t,ht,tl,tr⟩ := smaller hd (show 0 < b-a by grind)
      rw [←s]
      exact ⟨a+t,by grind,by grind,e _ (by grind) (by grind) (by grind)⟩
    by_cases t : b = y
    · obtain ⟨d,hd,e⟩ := r
      obtain ⟨k,hk,kl,kr⟩ := smaller hd (show 0 < b-a by grind)
      rw [←t]
      exact ⟨b-k,by grind,by grind,e _ (by grind) (by grind) (by grind)⟩
    exact ⟨y,by grind,by grind,by grind⟩
  obtain ⟨x,xl,xr,ex⟩ := x
  refine ⟨x,xl,xr,localZero df du xl xr p ?_⟩
  intro z hz hz'
  have := k z hz hz'
  grind

theorem afterPeak (hc : CompleteUnit R) (ef : Expr f) (eu : Expr u)
    (df : Diff f g) (du : Diff u v) (ew : Expr (W f g u v))
    (pos : ∀ x, 0 ≤ x → 0 < u x)
    (xs : List R) (ord : xs.Pairwise (· < ·))
    (peaks : ∀ x ∈ xs, Peak f u x)
    (ha : 0 ≤ a) (l : Peak f u a) (low : ∀ x ∈ xs, a < x) :
    Zeros (W f g u v) (fun x => a < x) (2*xs.length) := by
  induction xs generalizing a with
  | nil => exact Zeros.nil _
  | cons b xs ih =>
    obtain ⟨lo,ord⟩ := List.pairwise_cons.mp ord
    have ab := low b (by simp)
    have hb := peaks b (by simp)
    have p : 0 < b := by grind
    have tl := ih ord (fun x h => peaks x (List.mem_cons.mpr (.inr h))) (by grind : 0 ≤ b) hb lo
    obtain ⟨z,az,zb,w⟩ := between hc ef eu df du pos ha ab l hb
    rw [List.length_cons, show 2*(xs.length+1)=0+1+(0+1+2*xs.length) by omega]
    exact Zeros.next az (simple ew w)
      (Zeros.next zb (simple ew (peakZero df du pos p hb)) tl)

def LocalMin (M : R → R) (x : R) : Prop :=
  ∃ ε : R, 0 < ε ∧ ∀ y, 0 ≤ y → x-ε < y → y < x+ε → M x ≤ M y

theorem peakAtMin {M : R → R}
    (pos : ∀ x, 0 ≤ x → 0 < M x)
    (eq : ∀ x, 0 ≤ x → f x/u x = (M x)⁻¹) (ha : 0 ≤ a)
    (h : LocalMin M a) : Peak f u a := by
  obtain ⟨d,hd,m⟩ := h
  refine ⟨d,hd,?_⟩
  intro y hy l r
  have mx := pos a ha
  have my := pos y hy
  rw [eq y hy,eq a ha]
  have h1 := Field.inv_mul_cancel (a:=M a) (by grind)
  have h2 := Field.inv_mul_cancel (a:=M y) (by grind)
  have z := mul_le_mul_of_nonneg_left (m y hy l r)
    (show 0 ≤ (M y)⁻¹ by have := inv_pos_iff.mpr my; grind)
  apply (mul_le_mul_iff_of_pos_right mx).mp
  grind

/-- Distinct positive local minima, at possibly different levels. An
    additional local minimum at zero incurs one more degree. -/
theorem localMinima (hc : CompleteUnit R)
    (hf : Minimal.Series (d+1) f) (hu : Form true (d+1) u)
    (M : R → R) (pos : ∀ x, 0 ≤ x → 0 < M x)
    (eq : ∀ x, 0 ≤ x → f x/u x = (M x)⁻¹)
    (nc : ∃ x, 0 < x ∧ M x ≠ M 0)
    (xs : List R) (ord : xs.Pairwise (· < ·))
    (mins : ∀ x ∈ xs, 0 < x ∧ LocalMin M x)
    (z : Nat) (endpoint : z = 0 ∨ (z = 1 ∧ LocalMin M 0)) :
    2*xs.length+z ≤ d := by
  have ef := (Form.general hf).expr
  obtain ⟨g,eg,df⟩ := ef.diff
  obtain ⟨v,ev,du⟩ := hu.expr.diff
  have ew : Expr (W f g u v) := (eg.mul hu.expr).sub (ef.mul ev)
  have pu : ∀ x, 0 ≤ x → 0 < u x := fun x h => (hu.sign x h).2 (by omega)
  have ne : ∃ x, 0 < x ∧ f x/u x ≠ f 0/u 0 := by
    obtain ⟨x,hx,h⟩ := nc
    have p := pos x (by grind)
    have q := pos 0 (by grind)
    refine ⟨x,hx,?_⟩
    rw [eq x (by grind),eq 0 (by grind)]
    intro bad
    have a := Field.inv_mul_cancel (a:=M x) (by grind)
    have b := Field.inv_mul_cancel (a:=M 0) (by grind)
    rw [bad] at a
    have e := inv_pos_iff.mpr q
    have u : M x-M 0 = 0 := Minimal.cancel (a:=(M 0)⁻¹) (by grind) (by grind)
    grind
  have peaks : ∀ x ∈ xs, Peak f u x :=
    fun x h => peakAtMin pos eq (by have := (mins x h).1; grind) (mins x h).2
  rcases endpoint with hz|⟨hz,m0⟩
  · cases xs with
    | nil => simp [hz]
    | cons a ys =>
      obtain ⟨lo,ord⟩ := List.pairwise_cons.mp ord
      have ha := (mins a (by simp)).1
      have pa := peaks a (by simp)
      have t := afterPeak hc ef hu.expr df du ew pu ys ord
        (fun x h => peaks x (List.mem_cons.mpr (.inr h))) (by grind : 0 ≤ a) pa lo
      have all := Zeros.next (show Nonneg R a from show 0 ≤ a by grind)
        (simple ew (peakZero df du pu ha pa)) t
      have := criticalPoints hc hf hu df du ne all
      rw [List.length_cons]
      omega
  · have t := afterPeak hc ef hu.expr df du ew pu xs ord peaks
      (by grind : (0:R) ≤ 0) (peakAtMin pos eq (by grind) m0) (fun x h => (mins x h).1)
    have all := t.relax (T:=Nonneg R) (fun x h => show 0 ≤ x by grind)
    have := criticalPoints hc hf hu df du ne all
    omega

#print axioms localMinima
end Critical
