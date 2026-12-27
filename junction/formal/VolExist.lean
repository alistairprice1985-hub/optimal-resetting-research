import VolODE
import VolFixed
import VolSuper
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Vol
open Short.Taylor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c r L K M : R} {w f g : R → R}

theorem Speed.box (s : Speed L w) (hc : CompleteUnit R) (hl : 0 ≤ L) :
    ∃ K, Box L K w := by
  obtain ⟨_,d⟩ := s.regular
  obtain ⟨_,K,p⟩ := bounded hc d hl
  exact ⟨K,fun _ h => ⟨le_trans zero_le_one (s.floor _ h),(p _ h).2⟩⟩

theorem phiMono (hc : CompleteUnit R) (a b : R) (hr : 0 ≤ r) (k : Box L K w)
    (p : Box L M f) (q : Box L M g) (h : Below L f g) :
    Below L (phi a b r w f) (phi a b r w g) := by
  have e := integralMono hc (k.mul p) (k.mul q)
    (fun x hx => mul_le_mul_of_nonneg_left (h x hx) (k x hx).1)
  have t := integralMono hc ((k.mul p).map hc) ((k.mul q).map hc) e
  intro x hx
  have := mul_le_mul_of_nonneg_left (t _ hx) hr
  unfold phi
  grind

/-- The first application of phi to a bounded fixed point gives regularity.
The second gives a global twice differentiable extension. -/
theorem solve (hc : CompleteUnit R) (hl : 0 ≤ L) (s : Speed L w)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    ∃ F g h, D F g ∧ D g h ∧ F 0=a ∧ g 0=b ∧
      ∀ x, Inside L x → h x=r*w x*F x := by
  obtain ⟨K,k⟩ := s.box hc hl
  obtain ⟨W,M,d,t⟩ := supersolution hc hl s k ha hb hr
  have pos (f) (q : Box L M f) : Nonneg L (phi a b r w f) := by
    intro x hx
    have := mul_nonneg hr ((((k.mul q).map hc).map hc) x hx).1
    have := mul_nonneg hb hx.1
    unfold phi
    grind
  obtain ⟨U,u,out,fix⟩ := fixed hc hl d pos (fun _ _ => phiMono hc a b hr k) t
  have all : GlobalBox (K*M) (wt w U) := by
    intro x _
    by_cases l : Inside L x
    · exact k.mul u x l
    have y := k.mul u 0 ⟨le_refl _,hl⟩
    unfold wt
    rw [out x l]
    grind
  let V := phi a b r w U
  have v : Box L M V := by
    intro x hx
    change 0 ≤ phi a b r w U x ∧ phi a b r w U x ≤ M
    rw [←fix x hx]
    exact u x hx
  have agree : ∀ x, Inside L x → phi a b r w V x=V x := by
    intro x hx
    apply le_antisymm
    · exact phiMono hc a b hr k v u (fun y hy => by rw [fix y hy]; exact le_refl _) _ hx
    exact phiMono hc a b hr k u v (fun y hy => by rw [fix y hy]; exact le_refl _) _ hx
  obtain ⟨_,dw⟩ := s.regular
  have p : Regular (wt w V) := ⟨_,dw.mul (phiD a b r (all.primitive hc).2)⟩
  obtain ⟨i,j⟩ := ftc hc p
  obtain ⟨z,e⟩ := ftc hc (show Regular (I (wt w V)) from ⟨_,j⟩)
  refine ⟨_,_,_,phiD a b r e,(D.const b).add (scaled r j),?_,?_,?_⟩
  · unfold phi; rw [z]; grind
  · rw [i]; grind
  intro x hx
  rw [agree _ hx]
  unfold scale wt
  grind

theorem solutionExists (hc : CompleteUnit R) (hl : 0 ≤ L) (s : Speed L w)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : ∃ U, Solution L w a b U := by
  classical
  let U := fun r => if hr : 0 ≤ r then Classical.choose (solve hc hl s ha hb hr)
    else fun _ => 0
  refine ⟨U,?_⟩
  intro r hr
  unfold U
  rw [dif_pos hr]
  exact Classical.choose_spec (solve hc hl s ha hb hr)

theorem transferExists (hc : CompleteUnit R) (hl : 0 ≤ L) (s : Speed L w) :
    ∃ C S, Transfer L w C S := by
  obtain ⟨C,u⟩ := solutionExists hc hl s zero_le_one (le_refl _)
  obtain ⟨S,v⟩ := solutionExists hc hl s (le_refl _) zero_le_one
  exact ⟨C,S,s,u,v⟩

theorem pairExists (hc : CompleteUnit R) (hl : 0 < L) (s : Speed L w) :
    ∃ C S, Transfer L w C S ∧ Pair (kernel hc s) C S := by
  obtain ⟨C,S,p⟩ := transferExists hc (le_of_lt hl) s
  exact ⟨C,S,p,p.pair hc hl⟩

theorem suffix (s : Speed 1 w) (hb : 0 ≤ b) (unit : b+c=1) :
    Speed c (fun x => w (b+x)) := by
  obtain ⟨_,dw⟩ := s.regular
  refine ⟨⟨_,shiftD dw hb⟩,?_⟩
  intro x hx
  obtain ⟨_,_⟩ := hx
  exact s.floor _ ⟨by grind,by grind⟩

theorem physicalExists (hc : CompleteUnit R) (s : Speed 1 w)
    (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1) :
    ∃ C S A B P T V W, Transfer 1 w C S ∧ Transfer c (fun x => w (b+x)) A B ∧
        Matches b c C S B P T V W := by
  obtain ⟨C,S,p⟩ := transferExists hc zero_le_one s
  obtain ⟨A,B,q⟩ := transferExists hc (le_of_lt hl) (suffix s hb unit)
  obtain ⟨P,T,V,W,z⟩ := physical hc p q hb hl unit (fun _ _ => rfl)
  exact ⟨C,S,A,B,P,T,V,W,p,q,z⟩

#print axioms solve
#print axioms pairExists
#print axioms physicalExists
end Short.Vol
