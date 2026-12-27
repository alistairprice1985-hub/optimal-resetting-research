import MomentsLeibniz
open Upper
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
namespace Moments
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


theorem Der.unique {f df h dh : R → R} (d : Der f df) (e : Der h dh)
    (eq : ∀ x, 0 < x → f x = h x) {x : R} (hx : 0 < x) : df x = dh x := by
  obtain ⟨t,ht,w,hw,W⟩ := (d.sub e) x hx
  obtain ⟨y,hy,s,j⟩ := smaller ht hx
  have a : df x - dh x = 0 := by
    apply fermat (t:=(0:R)) (by grind) zero_le_one hy hw
    intro z l r
    have k := W z (by grind) (by grind)
    dsimp only at k
    rw [eq (x+z) (by grind),eq x hx] at k
    grind
  grind

variable {g m : Nat → R → R} {n : Nat} {x : R}

theorem Ladder.unique (d : Ladder g n) (e : Ladder m n)
    (eq : ∀ y, 0 < y → g 0 y = m 0 y) (i : Nat) (hi : i ≤ n) :
    ∀ y, 0 < y → g i y = m i y := by
  induction i with
  | zero => exact eq
  | succ i ih =>
    intro y hy
    have a := (d i (by omega)).unique (e i (by omega)) (ih (by omega)) hy
    have b := cast_pos (R:=R) i
    have c := Field.inv_mul_cancel (a:=((i+1:Nat):R)) (by grind)
    grind

/-- Normalized derivatives of F = 1 - r g. -/
def hit (g : Nat → R → R) : Nat → R → R
  | 0 => fun x => 1-x*g 0 x
  | i+1 => fun x => g i x - x*g (i+1) x

def Renewal (m g : Nat → R → R) :=
  ∀ x, 0 < x → m 0 x*(1-x*g 0 x) = g 0 x

theorem ladderHit (d : Ladder g n) : Ladder (hit g) n := by
  intro i hi
  cases i with
  | zero =>
    apply ((Der.const 1).sub (Der.id.mul (d 0 hi))).eq
    intro x
    rw [hit,Semiring.natCast_succ,Semiring.natCast_zero]
    grind
  | succ i =>
    apply ((d i (by omega)).sub (Der.id.mul (d (i+1) hi))).eq
    intro x
    rw [hit,Semiring.natCast_succ (i+1)]
    grind

theorem renewalAt (e : Ladder m n) (d : Ladder g n) (h : Renewal m g)
    (hx : 0 < x) {k : Nat} (hk : k ≤ n)
    (z : ∀ i, 0 < i → i ≤ k → m i x = 0) :
    m 0 x*hit g k x = g k x := by
  have v : Ladder (convolution m (hit g)) n :=
    fun _ hj => convolution_der e (ladderHit d) hj
  have eq : convolution m (hit g) k x = g k x := by
    apply v.unique d _ k hk x hx
    intro y hy
    simp only [convolution,partialSum,hit]
    have := h y hy
    grind
  have u : ∀ j, j ≤ k → partialSum (fun i => m i x*hit g (k-i) x) (j+1)
      = m 0 x * hit g k x := by
    intro j
    induction j with
    | zero => intro; simp only [partialSum,Nat.sub_zero]; grind
    | succ j ih =>
      intro hj
      rw [partialSum,ih (by omega),z (j+1) (by omega) hj]
      grind
  exact (u k (by omega)).symm.trans eq

theorem geometricAt (e : Ladder m n) (d : Ladder g n) (h : Renewal m g)
    (hx : 0 < x) {k : Nat} (hk : k ≤ n)
    (z : ∀ i, 0 < i → i ≤ k → m i x = 0) :
    g k x = (g 0 x)^(k+1) := by
  induction k with
  | zero => rw [Semiring.pow_succ,Semiring.pow_zero]; grind
  | succ k ih =>
    have l := renewalAt e d h hx hk z
    rw [hit] at l
    have s := h x hx
    have p : g (k+1) x = g k x*g 0 x := by
      have a := congrArg (fun t => t * (1-x*g 0 x)) l
      have b := congrArg (fun t => t * (g k x-x*g (k+1) x)) s
      dsimp only at a b
      grind
    rw [p,ih (by omega) (fun i hi hi' => z i hi (by omega)),Semiring.pow_succ _ (k+1)]

theorem vanishJ (e : Ladder m n) (d : Ladder g n) (h : Renewal m g)
    (hx : 0 < x) {k : Nat} (hk : k+1 ≤ n)
    (z : ∀ i, 0 < i → i ≤ k+1 → m i x = 0) : J g k x = 0 := by
  have geo : ∀ i, i ≤ k+1 → g i x = (g 0 x)^(i+1) :=
    fun i hi => geometricAt e d h hx (by omega) (fun l hl hu => z l hl (by omega))
  have eq : ∀ j, j ≤ k+1 →
      partialSum (fun i => g i x * g (k-i) x) j = (j:R)*g (k+1) x := by
    intro j
    induction j with
    | zero => intro; rw [partialSum,Semiring.natCast_zero]; grind
    | succ j ih =>
      intro hj
      have w : g j x*g (k-j) x = g (k+1) x := by
        rw [geo j (by omega),geo (k-j) (by omega),geo (k+1) (by omega),
          ←Semiring.pow_add,show j+1+(k-j+1)=k+1+1 by omega]
      rw [partialSum,ih (by omega),w,Semiring.natCast_succ]
      grind
  rw [J,eq _ (by omega)]
  grind

/-- Multiplicities carried by signed normalized derivatives of the mean.
    The j=0 entry is minus its first derivative. -/
def Stationary (m : Nat → R → R) := fun i => m (i+1)

theorem transfer (e : Ladder m n) (d : Ladder g n) (h : Renewal m g)
    {b : R} {y : Nat → R} (r : Roots (Stationary m) n b y) :
    Roots (J g) n b y := by
  refine ⟨r.range,r.mono,?_⟩
  intro i j ij hj eq
  apply vanishJ e d h (r.range i (by omega)).1 (by omega)
  intro l hl hu
  have s := r.mono i (i+(l-1)) (by omega) (by omega)
  have t := r.mono (i+(l-1)) j (by omega) hj
  have p := r.vanish i (i+(l-1)) (by omega) (by omega) (by grind)
  unfold Stationary at p
  rw [show i+(l-1)-i+1=l by omega] at p
  exact p
end Moments
