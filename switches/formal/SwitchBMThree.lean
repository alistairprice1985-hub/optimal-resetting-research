import SwitchBMObstruction
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.BM
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y z a b c p q s t r h : R} {n k : Nat}
variable {f g u v : R → R}
variable {E : R → R}
variable {F G : R → R → R} {ws : List (R → R)}
open FirstStep
variable {μ ν : List (R × R)}


theorem noonGap (e : Exponential E) (m : Law μ) (w : Min (loss E μ) 100000 1)
    (l : 0<b) :
    100001*(transformF E μ (1/b)-transformF E μ 1)≤
      (b*b-1)*transformF E μ 1*(1-transformF E μ (1/b)) := by
  have c : (0:R)<100000 := by grind
  have t : 1/b*b=1 := denom l
  have u : 0<1/b := by apply (mul_lt_mul_iff_of_pos_right l).mp; grind
  have r := scoreEq e m c (zero_lt_one (R:=R))
  have v := scoreEq e m c u
  have i := w.best (1/b) (le_of_lt u)
  unfold loss at i
  let X := transformF E μ 1
  let Z := transformF E μ (1/b)
  have xp : 0<1-X := missPos e m (by grind)
  have zp : 0<1-Z := missPos e m u
  have a : score E μ 100000 1*(100001*(1-X))=X := by unfold scaleF miss at r; unfold X; grind
  have d : score E μ 100000 (1/b)*((b*b+100000)*(1-Z))=Z := by
    have o : scaleF 100000 (1/b)*(b*b)=b*b+100000 := by unfold scaleF; grind
    have g := congrArg (fun u => u*(b*b)) v
    have p := congrArg (fun u => u*score E μ 100000 (1/b)*(1-Z)) o
    have h : 1/b*(1/b)*(b*b)=1 := by grind
    have := congrArg (fun u => u*Z) h
    unfold miss at g
    unfold Z at *; grind
  have y := mul_pos (mul_pos (show (0:R)<100001 by grind) xp)
    (mul_pos (show 0<b*b+100000 by have := mul_pos l l; grind) zp)
  have := mul_le_mul_of_nonneg_right i (le_of_lt y)
  have := congrArg (fun u => u*((b*b+100000)*(1-Z))) a
  have := congrArg (fun u => u*(100001*(1-X))) d
  unfold Z X at *; grind

theorem noPair (e : Exponential E) (m : Law [(a,p),(b,q)])
    (w : Min (loss E [(a,p),(b,q)]) 100000 1)
    (u : Min (loss E [(a,p),(b,q)]) 25000 2) : False := by
  let μ := [(a,p),(b,q)]
  have ap := m.valid.head.1
  have bp := m.valid.tail.head.1
  have pp := m.valid.head.2
  have qp := m.valid.tail.head.2
  dsimp only at ap bp pp qp
  have ab : a<b := (List.pairwise_cons.mp m.ordered).1 (b,q) (by simp)
  have s : p+q=1 := by
    have := m.norm; simp only [mix,total] at this; grind
  have z := contactEq e m (by grind) w
  have t := contactEq e m (by grind) u
  have d : Duo E a b p q (E (-a)) (E (-b)) (transformF E μ 1) (transformF E μ 2)
      (transformF E μ (1/b)) := by
    refine ⟨e,ap,ab,pp,qp,s,rfl,rfl,?_,?_,transformPos e m _,transformLt e m (by grind),
      transformPos e m _,transformLt e m (by grind),?_,?_,noonGap e m w bp,?_⟩
    · simp only [μ,transformF,mix,total,heat,Semiring.mul_one]; grind
    · simp only [μ,transformF,mix,total,heat]
      rw [show -a*2= -a+ -a by grind,show -b*2= -b+ -b by grind,e.add,e.add]; grind
    · simp only [μ,transformF,scaleF,moment,miss,mix,total,heat,Semiring.mul_one] at z ⊢
      grind
    · simp only [μ,transformF,scaleF,moment,miss,mix,total,heat] at t ⊢
      rw [show -a*2= -a+ -a by grind,show -b*2= -b+ -b by grind,e.add,e.add] at t ⊢; grind
    intro h
    have d : 1/b*b=1 := denom bp
    have y : 1/b≤1 := by apply (mul_le_mul_iff_of_pos_right bp).mp; grind
    have n := mul_le_mul_of_nonneg_left y (le_of_lt ap)
    have := mul_le_mul_of_nonneg_left (e.mono (show -a≤ -a*(1/b) by grind)) (le_of_lt pp)
    simp only [μ,transformF,mix,total,heat]
    rw [show -b*(1/b)= -1 by grind]; grind
  exact d.impossible

theorem threeSites (e : Exponential E) (m : Law μ)
    (w : WinsAt E μ 100000 1) (u : WinsAt E μ 25000 4) : 3≤μ.length := by
  have v := (win e m (show (0:R)<100000 by grind) (zero_lt_one (R:=R))).mp
    (by rw [show (1:R)*1=1 by grind]; exact w)
  have y := (win e m (show (0:R)<25000 by grind) (show (0:R)<2 by grind)).mp
    (by rw [show (2:R)*2=4 by grind]; exact u)
  cases μ with
  | nil => exact False.elim (m.ne rfl)
  | cons i μ =>
    cases μ with
    | nil =>
      have s : i.2=1 := by have := m.norm; simp only [mix,total] at this; grind
      have z := contactEq e m (by grind) v
      simp only [scaleF,moment,miss,transformF,mix,total,heat,Semiring.mul_one,s] at z
      have a := m.valid.head.1; have := e.lower (-i.1); have p := e.pos (-i.1)
      have := mul_le_mul_of_nonneg_right (e.lower (-i.1)) (le_of_lt p)
      have := mul_pos a p; grind
    | cons j ν =>
      cases ν with
      | nil => exact False.elim (noPair e m v y)
      | cons => simp

#print axioms threeSites
end Switch.BM
