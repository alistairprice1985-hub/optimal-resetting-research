import SwitchBMRolle
import SwitchBMBinary
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.BM
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y z a b c p q s t r h : R} {n k : Nat}
variable {f g u v : R → R}


theorem Nice.sign (m : Nice f) (p : 0<f x) :
    ∃ d, 0<d ∧ ∀ y, x-d<y → y<x+d → 0<f y := by
  obtain ⟨v,b,e⟩ := m.diff.regular x
  obtain ⟨d,l,h⟩ := keepsign p (t:=0) (le_refl _) zero_le_one b
  refine ⟨d,l,?_⟩
  intro y u w
  have h := h (y-x) (by grind) (by grind)
  rw [←e,show x+(y-x)=y by grind] at h; exact h

theorem between (h : a<b) : ∃ x, a<x ∧ x<b := by
  obtain ⟨d,l,m,_⟩ := smaller (show 0<b-a by grind) (zero_lt_one (R:=R))
  exact ⟨a+d,by grind⟩

theorem Nice.intermediate (hc : CompleteUnit R) (m : Nice f) (l : 0<f a) (b0 : f b<0)
    (ab : a<b) : ∃ x, a<x ∧ x<b ∧ f x=0 := by
  apply Classical.byContradiction; intro no
  have nz (x : R) (h : a≤x) (u : x≤b) : f x≠0 := by
    intro e; exact no ⟨x,by grind,by grind,e⟩
  let L := fun t => a+t*(b-a)
  have bl : 0<b-a := by grind
  have seg (t : R) (l : 0≤t) (h : t≤1) : a≤L t ∧ L t≤b := by
    have := mul_nonneg l (le_of_lt bl)
    have := mul_le_mul_of_nonneg_right h (le_of_lt bl)
    unfold L; grind
  let S := fun t => 0≤t ∧ t≤1 ∧ 0<f (L t)
  have u : S 0 := ⟨le_refl _,by grind,by rw [show L 0=a by unfold L; grind]; exact l⟩
  obtain ⟨t,p,q⟩ := hc S u (fun _ h => ⟨h.1,h.2.1⟩)
  have tl := p _ u
  have th := q 1 (fun _ h => h.2.1)
  have w := nz _ (seg t tl th).1 (seg t tl th).2
  have near (d : R) (dp : 0<d) :
      ∃ e, 0<e ∧ ∀ z, t-e<z → z<t+e → L t-d<L z ∧ L z<L t+d := by
    obtain ⟨e,h,g⟩ := Fixed.tiny (b-a) dp
    refine ⟨e,h,?_⟩
    intro z l u
    have := mul_lt_mul_of_pos_right l bl; have := mul_lt_mul_of_pos_right u bl
    unfold L; grind
  by_cases h : 0<f (L t)
  · have k : t<1 := by
      by_cases e : t=1
      · rw [show L t=b by unfold L; grind] at h; grind
      grind
    obtain ⟨d,v,s⟩ := m.sign h
    obtain ⟨e,y,j⟩ := near d v
    obtain ⟨r,rp,g,i⟩ := smaller y (show 0<1-t by grind)
    have a := j (t+r) (by grind) (by grind)
    have := p (t+r) ⟨by grind,by grind,s _ a.1 a.2⟩; grind
  obtain ⟨d,v,s⟩ := m.neg.sign (x:=L t) (by grind)
  obtain ⟨e,y,j⟩ := near d v
  have := q (t-e) (by
    intro z l
    have k := p z l
    by_cases u : t-e<z
    · have a := j z u (by grind)
      have := s _ a.1 a.2; have := l.2.2; grind
    grind)
  grind

def LocalDer (f g : R → R) :=
  ∃ xs : List R, ∀ a b, a<b → (∀ x∈xs, x≤a ∨ b≤x) →
    ∃ u, Nice u ∧ (∀ x, a≤x → x≤b → f x=u x) ∧
      ∀ x, a<x → x<b → g x=der u x

theorem LocalDer.ofNice (v : Nice f) : LocalDer f (der f) :=
  ⟨[],fun _ _ _ _ => ⟨f,v,by simp,by simp⟩⟩

theorem LocalDer.same (d : LocalDer f g) (h : ∀ x, g x=u x) :
    LocalDer f u := (show g=u from funext h) ▸ d

theorem LocalDer.add (d : LocalDer f g) (e : LocalDer u v) :
    LocalDer (fun x => f x+u x) (fun x => g x+v x) := by
  obtain ⟨xs,h⟩ := d; obtain ⟨ys,k⟩ := e
  refine ⟨xs++ys,?_⟩
  intro a b l c
  obtain ⟨p,m,z,w⟩ := h a b l (fun _ i => c _ (by simp [i]))
  obtain ⟨q,n,r,s⟩ := k a b l (fun _ i => c _ (by simp [i]))
  refine ⟨_,m.add n,?_,?_⟩
  · intro x g h; dsimp only; rw [z x g h,r x g h]
  intro x g h; dsimp only; rw [w x g h,s x g h,m.dAdd n]

theorem LocalDer.sub (d : LocalDer f g) (e : LocalDer u v) :
    LocalDer (fun x => f x-u x) (fun x => g x-v x) := by
  obtain ⟨xs,h⟩ := d; obtain ⟨ys,k⟩ := e
  refine ⟨xs++ys,?_⟩
  intro a b l c
  obtain ⟨p,m,z,w⟩ := h a b l (fun _ i => c _ (by simp [i]))
  obtain ⟨q,n,r,s⟩ := k a b l (fun _ i => c _ (by simp [i]))
  refine ⟨_,m.sub n,?_,?_⟩
  · intro x g h; dsimp only; rw [z x g h,r x g h]
  intro x g h; dsimp only; rw [w x g h,s x g h,m.dSub n]

theorem LocalDer.scale (d : LocalDer f g) (c : R) :
    LocalDer (fun x => c*f x) (fun x => c*g x) := by
  obtain ⟨xs,h⟩ := d
  refine ⟨xs,?_⟩
  intro a b l u
  obtain ⟨p,m,z,w⟩ := h a b l u
  refine ⟨_,(Nice.const c).mul m,?_,?_⟩
  · intro x g h; dsimp only; rw [z x g h]
  intro x g h; dsimp only; rw [w x g h,m.dScale]

#print axioms Nice.intermediate
end Switch.BM
