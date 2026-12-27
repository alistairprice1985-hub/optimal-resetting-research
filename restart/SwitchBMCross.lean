import SwitchBMSides
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.BM
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y z a b c p q s t r h : R} {n k : Nat}
variable {f g u v : R → R}


theorem LocalDer.rise (d : LocalDer f g) (hc : CompleteUnit R) (ab : a<b)
    (v : ∀ x, a<x → x<b → 0<g x) : f a < f b := by
  obtain ⟨xs,w⟩ := d
  have p : ∀ u z, a≤u → z≤b → u<z → (∀ x∈xs, x≤u ∨ z≤x) →
      ∃ U, Nice U ∧ (∀ x, u≤x → x≤z → f x=U x) ∧ ∀ x, u<x → x<z → g x=der U x :=
    fun _ _ _ _ => w _ _
  clear w
  induction xs generalizing a b with
  | nil =>
    obtain ⟨u,n,w,q⟩ := p _ _ (le_refl _) (le_refl _) ab (by simp)
    obtain ⟨x,l,h,e⟩ := meanValue hc ab n
    have z := v x l h; rw [q _ l h] at z
    rw [w a (le_refl _) (le_of_lt ab),w b (le_of_lt ab) (le_refl _)]
    have := mul_pos z (show 0<b-a by grind); grind
  | cons i xs ih =>
    have step (x y : R) (l : a≤x) (m : x<y) (r : y≤b) (s : i≤x ∨ y≤i) : f x<f y := by
      refine ih m (fun t q h => v t (lt_of_le_of_lt l q) (lt_of_lt_of_le h r)) ?_
      intro u z u0 z1 h b
      refine p u z (le_trans l u0) (le_trans z1 r) h ?_
      intro t j
      rcases List.mem_cons.mp j with rfl|j
      · rcases s with w|w
        · exact .inl (le_trans w u0)
        exact .inr (le_trans z1 w)
      exact b _ j
    by_cases i0 : i≤a ∨ b≤i
    · exact step _ _ (le_refl _) ab (le_refl _) i0
    have q : a<i ∧ i<b := by clear ih p step v; grind
    exact lt_trans (step a i (le_refl _) q.1 (le_of_lt q.2) (.inr (le_refl _)))
      (step i b (le_of_lt q.1) q.2 (le_refl _) (.inl (le_refl _)))

theorem Nice.keep {P : R → Prop} (d : Nice g) (hc : CompleteUnit R) (z : ∀ x, P x → g x≠0)
    (span : ∀ x y, P x → P y → ∀ a, x<a → a<y → P a)
    (m : P x) (n : P y) (l : 0<g x) : 0<g y := by
  by_cases h : 0<g y
  · exact h
  have g0 : g y<0 := by have := z y n; grind
  by_cases r : x<y
  · obtain ⟨a,b,c,e⟩ := d.intermediate hc l g0 r
    exact False.elim (z a (span _ _ m n a b c) e)
  have a : y<x := by by_cases w : x=y <;> grind
  obtain ⟨a,b,c,e⟩ := d.neg.intermediate hc (by grind : 0< -g y) (by grind : -g x<0) a
  have := z a (span _ _ n m a b c)
  grind

def Fades (f : R → R) := ∀ d, 0<d → ∃ b, ∀ x, b<x → -d<f x ∧ f x<d

theorem LocalDer.root (hc : CompleteUnit R) (d : LocalDer f (fun x => v x*g x))
    (nice : Nice g) (pos : ∀ x, a<x → 0<v x) (ab : a<b) (tie : f a=f b) :
    ∃ x, a<x ∧ x<b ∧ g x=0 := by
  apply Classical.byContradiction; intro h
  let P := fun x => a<x ∧ x<b
  have z (x : R) (l : P x) : g x≠0 := fun e => h ⟨x,l.1,l.2,e⟩
  have seg : ∀ x y, P x → P y → ∀ t, x<t → t<y → P t := by unfold P; intros; grind
  obtain ⟨c,l,r⟩ := between ab
  by_cases e : 0<g c
  · have := d.rise hc ab (fun x m n => mul_pos (pos x m)
      (nice.keep hc z seg (x:=c) (y:=x) ⟨l,r⟩ ⟨m,n⟩ e))
    grind
  have w : 0< -g c := by have := z c ⟨l,r⟩; grind
  have := (d.scale (-1)).rise hc ab (by
    intro x u n
    have b := nice.neg.keep hc (P:=P) (by intro i m; have := z i m; grind) seg
      (x:=c) (y:=x) ⟨l,r⟩ ⟨u,n⟩ w
    have := mul_pos (pos x u) b; grind)
  grind

theorem LocalDer.endRoot (hc : CompleteUnit R) (d : LocalDer f (fun x => v x*g x))
    (nice : Nice g) (pos : ∀ x, a<x → 0<v x) (z : f a=0) (lim : Fades f) :
    ∃ x, a<x ∧ g x=0 := by
  apply Classical.byContradiction; intro h
  have no : ∀ x, 0<x-a → g x≠0 := fun x l e => h ⟨x,by grind,e⟩
  have seg : ∀ x y, 0<x-a → 0<y-a → ∀ t, x<t → t<y → 0<t-a := by intros; grind
  let c := a+1
  have b : a<c := by unfold c; grind
  by_cases w : 0<g c
  · have m (x y : R) (l : a≤x) (k : x<y) : f x<f y := by
      apply d.rise hc k; intro s p _
      exact mul_pos (pos _ (by grind)) (nice.keep hc (P:=fun x => 0<x-a) no seg (x:=c) (y:=s) (by grind) (by grind) w)
    have := m _ _ (le_refl a) b
    obtain ⟨r,t⟩ := lim (f c) (by grind)
    by_cases q : r<c
    · have := t c q; grind
    have := t (r+1) (by grind); have := m c (r+1) (by grind) (by grind); grind
  have q : 0< -g c := by have := no c (by grind); grind
  have m (x y : R) (l : a≤x) (k : x<y) : f y<f x := by
    have s := (d.scale (-1)).rise hc k (by
      intro s p _
      have w := nice.neg.keep hc (P:=fun x => 0<x-a) (by intro i l; have := no i l; grind) seg
        (x:=c) (y:=s) (by grind) (by grind) q
      have := mul_pos (pos s (by grind)) w
      grind)
    grind
  have := m _ _ (le_refl a) b
  obtain ⟨r,t⟩ := lim (-f c) (by grind)
  by_cases q : r<c
  · have := t c q; grind
  have := t (r+1) (by grind); have := m c (r+1) (by grind) (by grind); grind

#print axioms LocalDer.endRoot
end Switch.BM
