import TaperCancellation
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

variable {qs : List R} {P s₀ V A₀ : R → R} {φ : (Nat → R) → R → R}

theorem orderPad (l : -1≤y) (q : 0≤d) (i : Nat) : 0≤read (pad d i) (2*i) y := by
  induction i with
  | zero => exact le_refl _
  | succ i ih =>
    rw [pad,show 2*(i+1)=2*i+1+1 by omega,readStep,
      show drop (put (((i+1:Nat):R)*d) (put (((i+1:Nat):R)*d) (pad d i)))=
      put (((i+1:Nat):R)*d) (pad d i) from rfl,readStep]
    change 0≤((i+1:Nat):R)*d+y*(((i+1:Nat):R)*d+y*read (pad d i) (2*i) y)
    have t:=mul_nonneg (cast_nn (R:=R) (i+1)) q
    have :=mul_nonneg (show 0≤1+y by grind) t
    have :=mul_nonneg (sq_nonneg (a:=y)) ih
    grind (ematch := 0)

def OrderTrace (S : R → Prop) (δ : R) (τ : Nat → R) (n m : Nat) (f : R → R) (B C : R) :=
  ∃ p : Nat → R,stop (n+m) p ∧ Edge p C (16+32*δ*(m:R)) ∧
    ∀ y,S y → ∃ X, 1≤2*X ∧ (-1≤y → X≤6+16*(n:R)) ∧ f y+B+(1-y)*C=(1-y)^2*read p (n+m) y+chain τ m y*X

theorem OrderTrace.last (k₀ : 0<k) (l : ∀ y,S y → y≤1)
    (z : 4*δ*((2*k:Nat):R)≤1) (h : Book S δ 0 f H) (m : Ledger δ (2*k) H B C) :
    OrderTrace S δ τ (2*k) 0 f B C := by
  have k₁ : 0<(k:R) := by
    cases k with
    | zero => omega
    | succ k => rw [Semiring.natCast_succ];have := cast_nn (R:=R) k;grind
  obtain ⟨d,u⟩ := splitBy k₁ C
  have e : ((2*k:Nat):R)=2*(k:R) := by grind
  have d₀ : 0≤d := (mul_le_mul_iff_of_pos_left k₁).mp (by have := m.left;grind)
  have d₁ : d≤16 := (mul_le_mul_iff_of_pos_left k₁).mp (by have := m.right;grind)
  have j:=padEdge d k
  rw [u,normPos d₀] at j
  refine ⟨pad d k,padStop d k,j.loose (by rw [Semiring.natCast_zero];grind),?_⟩
  intro y w
  have a:=mul_le_mul_of_nonneg_left (padValue d₀ k y) (show 0≤1-y by have := l y w;grind)
  rw [u] at a
  have t:=m.lower
  have := h.bound w
  refine ⟨f y+B+(1-y)*C-(1-y)^2*read (pad d k) (2*k) y,?_,?_,?_⟩
  · grind
  · intro r
    have :=mul_nonneg (sq_nonneg (a:=1-y)) (orderPad r d₀ k)
    have :=mul_nonneg (show 0≤1+y by grind) m.left
    have :=m.right;have :=m.upper
    grind (ematch := 0)
  rw [chain,Nat.add_zero];grind

theorem OrderTrace.push (t : Nodes S δ τ (m+1))
    (p : (1-τ 0)*u=B+f (τ 0)) (q : (1-τ 0)*v=C+u)
    (s : ∀ y,S y → f y=f (τ 0)+(y-τ 0)*g y)
    (e : norm ((1-τ 0)*v-C)≤8)
    (h : OrderTrace S δ (drop τ) n m g u v) :
    OrderTrace S δ τ n (m+1) f B C := by
  obtain ⟨l,a,b,c⟩:=h
  have k:=t.small
  rw [Semiring.natCast_succ] at k
  refine ⟨_,consStop a v (τ 0),?_,?_⟩
  · rw [Semiring.natCast_succ];exact Edge.propagate t.left k t.head.2 e b
  intro y w
  obtain ⟨X,r,z,d⟩:=c y w
  refine ⟨X,r,z,?_⟩
  rw [Nat.add_succ,consRead a,chain]
  exact combine p q (s y w) d


theorem OrderTrace.build (hk : 0<k) (l : ∀ y,S y → y≤1)
    (d : 4*δ*((2*k:Nat):R)≤1) (z : i+m=2*k)
    (a : Nodes S δ τ m) (h : Book S δ m f H) (v : Ledger δ i H B C) :
    OrderTrace S δ τ (2*k) m f B C := by
  induction m generalizing i H B C f τ with
  | zero =>
    have := Nat.add_zero i
    rw [show i=2*k by omega] at v
    exact OrderTrace.last hk l d h v
  | succ m ih =>
    have s : 4*δ*((i:R)+1)≤1 := by
      rw [←z,Semiring.natCast_add,Semiring.natCast_succ] at d
      have := mul_nonneg a.left (cast_nn (R:=R) m)
      grind
    obtain ⟨hx,j⟩:=a.head
    obtain ⟨g,e,r⟩:=h.2 _ hx j
    have p : 0<1-τ 0 := by have := normSides (τ 0);have := a.quarter;grind
    obtain ⟨u,u₁⟩:=splitBy p (B+f (τ 0))
    obtain ⟨w,w₁⟩:=splitBy p (C+u)
    obtain ⟨ν,c⟩:=v.step a.left s j (h.val hx) u₁ w₁
    exact OrderTrace.push a u₁ w₁ e c (ih (i:=i+1) (by omega) a.tail r ν)

theorem orderDesign (hk : 0<k) (l : ∀ y,S y → y≤1)
    (a : Nodes S δ τ (2*k)) (h : Book S δ (2*k) f H) (s : 16*H≤1) :
    OrderTrace S δ τ (2*k) (2*k) (fun y => 2+f y) 0 (-1) := by
  have j := a.small
  let m := 2*k-1
  have n : 2*k=m+1 := by unfold m;omega
  have q : Book S δ (2*k) (fun y => 2+f y) (2+H) :=
    (Book.const (by rw [normPos (by grind)];exact le_refl _)).add h
  rw [n] at a h q
  obtain ⟨hx,r⟩:=a.head
  obtain ⟨g,o,t⟩:=q.2 _ hx r
  have p : 0<1-τ 0 := by have := normSides (τ 0);have := a.quarter;grind
  obtain ⟨B,u⟩:=splitBy p (2+f (τ 0))
  obtain ⟨C,w⟩:=splitBy p (B-1)
  obtain ⟨v,c⟩ := Ledger.first a.left a.quarter r h.nn s (h.val hx)
    (H:=2+H-norm (2+f (τ 0))) rfl u w
  have y:=OrderTrace.build hk l j (i:=1) (by omega) a.tail t v
  have e := OrderTrace.push a (f:=fun y => 2+f y) (B:=0) (C:=-1)
    (u:=B) (v:=C) (by grind) (by grind) o c y
  rw [←n] at e
  exact e


theorem orderBlueprint (hk : 0<k) (l : ∀ y,S y → y≤1)
    (a : Nodes S δ τ (2*k)) (h : Book S δ (2*k) f H) (s : 16*H≤1) (w : 0<z) :
    ∃ p : Nat → R,stop (2*(2*k)) p ∧ Edge p 0 (32*z) ∧ ∀ y,S y →
      ∃ X, z≤2*X ∧ (-1≤y → X≤z*(6+16*((2*k:Nat):R))) ∧ z*(1+y+f y)=(1-y)^2*read p (2*(2*k)) y+chain τ (2*k) y*X := by
  obtain ⟨p,b,e,m⟩:=orderDesign hk l a h s
  have v : 2*(2*k)=2*k+2*k := by omega
  rw [v]
  have i:=e.zero
  rw [minus,normPos (show (0:R)≤1 by grind)] at i
  refine ⟨fun j => z*p j,?_,?_,?_⟩
  · intro j q;have := b j q;grind
  · have lo:=a.small
    have j:=(i.loose (B:=32) (by grind)).scale (le_of_lt w)
    exact j.loose (by grind)
  intro y r
  obtain ⟨X,x,u,g⟩:=m y r
  refine ⟨z*X,by have := mul_le_mul_of_nonneg_left x (le_of_lt w);grind,fun l => mul_le_mul_of_nonneg_left (u l) (le_of_lt w),?_⟩
  rw [readScale]
  have e:=congrArg (fun v => z*v) g
  dsimp only at e
  grind


#print axioms orderBlueprint

end Optical.Taper
