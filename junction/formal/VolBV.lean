import VolStieltjes
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Vol
open Short.Taylor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {L a b c K r M : R} {w f : R → R}

theorem BVSpeed.box (s : BVSpeed L w) : ∃ K, Box L K w := by
  obtain ⟨_,d⟩ := s.variation
  obtain ⟨K,_,p⟩ := d.bound
  exact ⟨K,fun _ h => ⟨le_trans zero_le_one (s.floor _ h),(p _ h).2⟩⟩

theorem boundedSolve (hc : CompleteUnit R) (hl : 0 ≤ L)
    (k : Box L K w) (hk : 1 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    ∃ U M, Box L M U ∧ BV L U ∧ ∀ x, Inside L x → U x=phi a b r w U x := by
  have speed : Speed L (fun _ => K) := ⟨⟨_,D.const K⟩,fun _ _ => hk⟩
  have high : Box L K (fun _ => K) := fun _ _ => ⟨le_trans zero_le_one hk,le_refl _⟩
  obtain ⟨W,M,d,t⟩ := supersolution hc hl speed high ha hb hr
  have cap : Below L (phi a b r w W) W := by
    have x := integralMono hc (k.mul d) (high.mul d) (fun z l =>
      mul_le_mul_of_nonneg_right (k z l).2 (d z l).1)
    have e := integralMono hc ((k.mul d).map hc) ((high.mul d).map hc) x
    intro z l
    have := mul_le_mul_of_nonneg_left (e z l) hr
    apply le_trans _ (t z l)
    unfold phi
    grind
  have pos (f) (q : Box L M f) : Nonneg L (phi a b r w f) := by
    intro x hx
    have := mul_nonneg hr ((((k.mul q).map hc).map hc) x hx).1
    have := mul_nonneg hb hx.1
    unfold phi
    grind
  obtain ⟨U,u,_,fix⟩ := fixed hc hl d pos (fun _ _ => phiMono hc a b hr k) cap
  refine ⟨U,M,u,?_,fix⟩
  apply BV.mono
  intro x y l h e
  have p : Inside L x := ⟨l,le_trans h e⟩
  have q : Inside L y := ⟨le_trans l h,e⟩
  have d := (k.mul u).map hc
  have z := interval (d.integral hc p) (d.integral hc q) l h
    (fun _ i j => d _ ⟨le_trans l i,le_trans j e⟩)
  have t : I (I (wt w U)) x ≤ I (I (wt w U)) y := by grind
  have := mul_le_mul_of_nonneg_left t hr
  have := mul_le_mul_of_nonneg_left h hb
  rw [fix x p,fix y q]
  unfold phi
  grind

theorem BVSpeed.solves (s : BVSpeed L w) (hc : CompleteUnit R) (hl : 0 ≤ L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (z : ∀ x, f x=a+b*x) :
    ∃ U, Solves (bvKernel hc s).op f U := by
  classical
  obtain ⟨K,k⟩ := s.box
  have l : Inside L 0 := ⟨le_refl _,hl⟩
  have hk := le_trans (s.floor _ l) (k _ l).2
  have h := fun (r : R) (hr : 0 ≤ r) => boundedSolve hc hl k hk ha hb hr
  let U := fun r => if hr : 0 ≤ r then Classical.choose (h r hr) else fun _ => 0
  have spec (r : R) (hr : 0 ≤ r) :
      ∃ M, Box L M (U r) ∧ BV L (U r) ∧ ∀ x, Inside L x → U r x=phi a b r w (U r) x := by
    unfold U
    rw [dif_pos hr]
    exact Classical.choose_spec (h r hr)
  refine ⟨U,?_,?_,?_,?_,?_,?_⟩
  · apply BV.mono
    intro x y _ xy _
    rw [z x,z y]
    have := mul_le_mul_of_nonneg_left xy hb
    grind
  · intro x hx
    rw [z x]
    have := mul_nonneg hb hx.1
    grind
  · intro r hr
    obtain ⟨_,_,p,_⟩ := spec r hr
    exact p
  · intro r hr x hx
    obtain ⟨_,p,_⟩ := spec r hr
    exact (p x hx).1
  · intro r hr
    obtain ⟨M,p,_⟩ := spec r hr
    exact ⟨M,le_trans (p _ l).1 (p _ l).2,fun x hx => (p x hx).2⟩
  intro r hr x hx
  obtain ⟨_,_,_,e⟩ := spec r hr
  rw [z x]
  exact e x hx

theorem bvPair (hc : CompleteUnit R) (hl : 0 ≤ L) (s : BVSpeed L w) :
    ∃ C S, Pair (bvKernel hc s) C S := by
  obtain ⟨C,u⟩ := s.solves (f:=mono 0) hc hl zero_le_one (le_refl _) (by
    intro x; unfold mono; rw [Semiring.pow_zero]; grind)
  obtain ⟨S,v⟩ := s.solves (f:=mono 1) hc hl (le_refl _) zero_le_one (by
    intro x; unfold mono; rw [Semiring.pow_succ,Semiring.pow_zero]; grind)
  exact ⟨C,S,u,v⟩

theorem bvSuffix (s : BVSpeed 1 w) (hb : 0 ≤ b) (unit : b+c=1) :
    BVSpeed c (fun x => w (b+x)) := by
  obtain ⟨F,h⟩ := s.variation
  refine ⟨⟨fun t => F (b+t),?_⟩,?_⟩
  · intro x y l i j
    exact h _ _ (by grind) (by grind) (by grind)
  intro x hx
  obtain ⟨_,_⟩ := hx
  exact s.floor _ ⟨by grind,by grind⟩

theorem bvPath (hc : CompleteUnit R) (s : BVSpeed 1 w)
    (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1) :
    ∃ C S A B P T V W, Path b c (bvKernel hc s) (bvKernel hc (bvSuffix s hb unit)) C S A B ∧
      Matches b c C S B P T V W := by
  obtain ⟨C,S,p⟩ := bvPair hc zero_le_one s
  obtain ⟨A,B,q⟩ := bvPair hc (le_of_lt hl) (bvSuffix s hb unit)
  have y : Path b c (bvKernel hc s) (bvKernel hc (bvSuffix s hb unit)) C S A B :=
    ⟨hb,hl,unit,p,q,fun _ _ => rfl⟩
  obtain ⟨P,T,V,W,z⟩ := path hc y
  exact ⟨C,S,A,B,P,T,V,W,y,z⟩

#print axioms bvPath
end Short.Vol
