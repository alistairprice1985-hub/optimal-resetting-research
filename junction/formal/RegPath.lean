import RegLinear
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K A B : R} {f g u v w F G h : R → R}

theorem Density.box (s : Density L w) : ∃ K, Box L K w := by
  obtain ⟨K,_,p⟩ := s.variation.bound
  exact ⟨K,fun _ h => ⟨le_trans zero_le_one (s.floor _ h),(p _ h).2⟩⟩

theorem Density.solves (s : Density L w) (hc : CompleteUnit R) (hl : 0 ≤ L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (z : ∀ x, f x=a+b*x) :
    ∃ U, Solves (kernel hc s).op f U := by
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
  · apply ofBV
    apply BV.mono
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
    exact ofBV p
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

theorem regPair (hc : CompleteUnit R) (hl : 0 ≤ L) (s : Density L w) :
    ∃ C S, Pair (kernel hc s) C S := by
  obtain ⟨C,u⟩ := s.solves (f:=mono 0) hc hl zero_le_one (le_refl _) (by
    intro x; unfold mono; rw [Semiring.pow_zero]; grind)
  obtain ⟨S,v⟩ := s.solves (f:=mono 1) hc hl (le_refl _) zero_le_one (by
    intro x; unfold mono; rw [Semiring.pow_succ,Semiring.pow_zero]; grind)
  exact ⟨C,S,u,v⟩


theorem Reg.translate (q : Reg L f) (hb : 0 ≤ b) (bound : b+c ≤ L) :
    Reg c (fun x => f (b+x)) := by
  intro e he
  obtain ⟨F,h⟩ := q e he
  refine ⟨fun t => F (b+t),?_,?_⟩
  · intro x y l i j
    exact h.inc _ _ (by grind) (by grind) (by grind)
  intro x y l i j
  exact h.diff _ _ (by grind) (by grind) (by grind)

theorem regSuffix (s : Density 1 w) (hb : 0 ≤ b) (unit : b+c=1) :
    Density c (fun x => w (b+x)) := by
  refine ⟨s.variation.translate hb (by grind),?_⟩
  intro x hx
  obtain ⟨_,_⟩ := hx
  exact s.floor _ ⟨by grind,by grind⟩

theorem regPath (hc : CompleteUnit R) (s : Density 1 w)
    (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1) :
    ∃ C S A B P T V W, Path b c (kernel hc s) (kernel hc (regSuffix s hb unit)) C S A B ∧
      Matches b c C S B P T V W := by
  obtain ⟨C,S,p⟩ := regPair hc zero_le_one s
  obtain ⟨A,B,q⟩ := regPair hc (le_of_lt hl) (regSuffix s hb unit)
  have y : Path b c (kernel hc s) (kernel hc (regSuffix s hb unit)) C S A B :=
    ⟨hb,hl,unit,p,q,fun _ _ => rfl⟩
  obtain ⟨P,T,V,W,z⟩ := path hc y
  exact ⟨C,S,A,B,P,T,V,W,y,z⟩

#print axioms regPath

end Short.RI
