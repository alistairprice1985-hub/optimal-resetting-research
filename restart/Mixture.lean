import Std

/- A finite Horner proof of positivity for the fixed-rate family.
   Bound d B p says each coefficient through degree d is between -B and B,
   and all higher coefficients vanish. -/
open Std Lean.Grind Lean.Grind.OrderedRing
namespace Mixture
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def Bound : Nat → R → (R → R) → Prop
  | 0, B, p => ∃ x, -B ≤ x ∧ x ≤ B ∧ ∀ z, p z = x
  | n+1, B, p => ∃ x q, -B ≤ x ∧ x ≤ B ∧ Bound n B q ∧ ∀ z, p z = x + z*q z

variable {d : Nat} {B C : R} {p q : R → R}

theorem mono (h : Bound d B p) (bc : B ≤ C) : Bound d C p := by
  induction d generalizing p with
  | zero =>
    obtain ⟨x, l, u, e⟩ := h
    exact ⟨x, by grind, by grind, e⟩
  | succ d ih =>
    obtain ⟨x, f, l, u, hf, e⟩ := h
    exact ⟨x,f,by grind,by grind,ih hf,e⟩

theorem plus (h : Bound d B p) (i : Bound d C q) :
    Bound d (B+C) (fun z => p z + q z) := by
  induction d generalizing p q with
  | zero =>
    obtain ⟨x,l,u,e⟩ := h
    obtain ⟨y,j,k,f⟩ := i
    exact ⟨x+y,by grind,by grind,fun z => by dsimp; rw [e,f]⟩
  | succ d ih =>
    obtain ⟨x,r,l,u,hr,e⟩ := h
    obtain ⟨y,s,j,k,hs,f⟩ := i
    exact ⟨x+y,fun z => r z+s z,by grind,by grind,ih hr hs,
      fun z => by dsimp; rw [e,f]; grind⟩

theorem zeroB (d : Nat) (b : 0 ≤ B) : Bound d B (fun _ => 0) := by
  induction d with
  | zero => exact ⟨0,by grind,b,fun _ => rfl⟩
  | succ d ih => exact ⟨0,fun _ => 0,by grind,b,ih,fun _ => by grind⟩

theorem liftB (h : Bound d B p) : Bound (d+1) B p := by
  induction d generalizing p with
  | zero =>
    obtain ⟨x,l,u,e⟩ := h
    exact ⟨x,fun _ => 0,l,u,zeroB 0 (by grind),fun z => by dsimp; rw [e]; grind⟩
  | succ d ih =>
    obtain ⟨x,f,l,u,hf,e⟩ := h
    exact ⟨x,f,l,u,ih hf,e⟩

theorem negB (h : Bound d B p) : Bound d B (fun z => -p z) := by
  induction d generalizing p with
  | zero =>
    obtain ⟨x,l,u,e⟩ := h
    exact ⟨-x,by grind,by grind,fun z => by dsimp; rw [e]⟩
  | succ d ih =>
    obtain ⟨x,f,l,u,hf,e⟩ := h
    exact ⟨-x,fun z => -f z,by grind,by grind,ih hf,fun z => by dsimp; rw [e]; grind⟩

theorem shift (b : 0 ≤ B) (h : Bound d B p) : Bound (d+1) B (fun z => z*p z) :=
  ⟨0,p,by grind,b,h,fun _ => by grind⟩

theorem diffB (b : 0 ≤ B) (h : Bound d B p) :
    Bound (d+1) (B+B) (fun z => (1-z)*p z) := by
  have eq : (fun z => (1-z)*p z) = (fun z => p z + z*(-p z)) := by
    funext z; grind
  rw [eq]
  exact plus (liftB h) (shift b (negB h))

def H : Nat → R → R
  | 0, z => 2*z-1
  | n+1, z => (1-z)*H n z + z*(-((-1:R)^n))

theorem identity (n : Nat) (z : R) :
    (2-z)*H n z = (-1:R)^n*z - 2*(1-z)^(n+2) := by
  induction n with
  | zero => simp only [H, Semiring.pow_zero]; grind
  | succ n ih =>
    rw [H, Semiring.pow_succ (-1:R) n, Semiring.pow_succ (1-z) (n+2)]
    have e := congrArg (fun y => (1-z)*y) ih
    grind

theorem sign (n : Nat) : (-1:R)^n = 1 ∨ (-1:R)^n = -1 := by
  induction n with
  | zero => rw [Semiring.pow_zero]; exact .inl rfl
  | succ n ih => rw [Semiring.pow_succ]; grind

theorem twoPow (n : Nat) : (1:R) ≤ 2^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; grind
  | succ n ih => rw [Semiring.pow_succ]; grind

theorem hBound (n : Nat) : Bound (n+1) ((3:R)*2^n-1) (H n) := by
  induction n with
  | zero =>
    rw [Semiring.pow_zero]
    exact ⟨-1,fun _ => 2,by grind,by grind,⟨2,by grind,by grind,fun _ => rfl⟩,
      fun z => by rw [H]; grind⟩
  | succ n ih =>
    have s := sign (R := R) n
    have b := twoPow (R := R) n
    have c : Bound (n+1) (1:R) (fun _ => -((-1:R)^n)) :=
      ⟨-((-1:R)^n),fun _ => 0,by grind,by grind,zeroB n (by grind), fun _ => by grind⟩
    have r := plus (diffB (by grind) ih) (shift (by grind) c)
    exact mono r (by rw [Semiring.pow_succ (2:R) n]; grind)

/-- The final branch starts with the additional rate-a stage.
    The function represented here is g(z) F(z)/z, where g = 2-(2-a)z.
    Each recursive step emits one positive weight. -/
def Serial (a : R) : Nat → (R → R) → Prop
  | 0, P => ∃ w, 0 < w ∧ ∀ z, P z = a*w
  | d+1, P => ∃ w Q, 0 < w ∧ Serial a d Q ∧
                    ∀ z, P z = (2-(2-a)*z)*w + z*Q z

theorem invPos {x : R} (h : 0 < x) : 0 < x⁻¹ := by
  have e := Field.inv_mul_cancel (show x ≠ 0 by grind)
  apply Classical.byContradiction
  intro bad
  have j := mul_le_mul_of_nonneg_left (show x⁻¹ ≤ 0 by grind) (show 0 ≤ x by grind)
  grind

theorem fourPow (n : Nat) : (1:R) ≤ 4^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; grind
  | succ n ih => rw [Semiring.pow_succ]; grind

theorem realize {e a c : R} (hb : 0 ≤ B) (he : 0 ≤ e)
    (ha : 0 < a) (hr : 2 ≤ 3*(2-a))
    (h : Bound d B p) (budget : 4^d*(e*B) < c) :
    Serial a d (fun z => c + e*p z) := by
  induction d generalizing c p with
  | zero =>
    obtain ⟨x,l,u,f⟩ := h
    rw [Semiring.pow_zero] at budget
    have j := mul_le_mul_of_nonneg_left l he
    have b : 0 < c + e*x := by grind
    refine ⟨a⁻¹*(c+e*x),mul_pos (invPos ha) b,?_⟩
    intro z
    dsimp
    rw [f]
    have g := Field.inv_mul_cancel (show a ≠ 0 by grind)
    grind
  | succ d ih =>
    obtain ⟨x,q,l,u,hq,f⟩ := h
    rw [Semiring.pow_succ] at budget
    have j := mul_le_mul_of_nonneg_left l he
    have v := mul_le_mul_of_nonneg_left (fourPow (R := R) d) (mul_nonneg he hb)
    have eb := mul_nonneg he hb
    let w := (2:R)⁻¹*(c+e*x)
    have wp : 0 < w := mul_pos (invPos (by grind)) (by grind)
    have w2 : 2*w = c+e*x := by
      have k := Field.inv_mul_cancel (show (2:R) ≠ 0 by grind)
      unfold w
      grind
    have step := mul_le_mul_of_nonneg_left hr (show 0 ≤ w by grind)
    have next : 4^d*(e*B) < (2-a)*w := by grind
    refine ⟨w,fun z => (2-a)*w + e*q z,wp,ih hq next,?_⟩
    intro z
    dsimp
    rw [f]
    grind

/-- Positive weights and a cleared-denominator identity at all arguments. -/
def series (a z : R) : List R → R
  | [] => 0
  | w::ws => if ws.isEmpty then a*w else (2-(2-a)*z)*w + z*series a z ws

theorem weights {a : R} (h : Serial a d p) :
    ∃ ws : List R, ws.length = d+1 ∧ (∀ w ∈ ws, 0 < w) ∧
      (∀ z, p z = series a z ws) ∧ p 1 = a * ws.sum := by
  induction d generalizing p with
  | zero =>
    obtain ⟨w,hw,f⟩ := h
    exact ⟨[w],rfl,by simp [hw],fun z => by rw [f]; rfl,by rw [f]; simp; grind⟩
  | succ d ih =>
    obtain ⟨w,q,hw,hq,f⟩ := h
    obtain ⟨ws,len,pos,ev,atOne⟩ := ih hq
    have ne : ws.isEmpty = false := by cases ws <;> simp_all
    refine ⟨w::ws,by simp [len],?_,?_,?_⟩
    · simpa using And.intro hw pos
    · intro z
      rw [f, ev, series, ne]
      rfl
    · rw [f, atOne, List.sum_cons]
      grind

def U (u : R) (m : Nat) (z : R) := z^m * (u*(1-z)^2)

theorem uBound {u : R} (l : -1 ≤ u) (r : u ≤ 1) (m : Nat) :
    Bound (m+2) (2:R) (U u m) := by
  induction m with
  | zero =>
    refine ⟨u,fun z => -2*u+z*u,by grind,by grind,?_,?_⟩
    · exact ⟨-2*u,fun _ => u,by grind,by grind,
        ⟨u,by grind,by grind,fun _ => rfl⟩,fun _ => rfl⟩
    · intro z; rw [U,Semiring.pow_zero]; grind
  | succ m ih =>
    have e : U u (m+1) = (fun z => z*U u m z) := by
      funext z; simp only [U,Semiring.pow_succ]; grind
    rw [e]
    exact shift (by grind) ih

theorem fullBound {u : R} (l : -1 ≤ u) (r : u ≤ 1) (m : Nat) :
    Bound (m+2) ((4:R)*2^(m+1)) (fun z => H (m+1) z + U u m z) := by
  have k := twoPow (R:=R) (m+1)
  exact mono (plus (hBound (m+1)) (uBound l r m)) (by grind)


theorem budgetPow (m : Nat) : (4:R)^(m+2)*(4*2^(m+1)) < 16^(m+2) := by
  induction m with
  | zero => grind
  | succ m ih =>
    rw [Semiring.pow_succ (4:R) (m+2), Semiring.pow_succ (2:R) (m+1),
        Semiring.pow_succ (16:R) (m+2)]
    have h := mul_pos (show (0:R)<4^(m+2) by have := fourPow (R:=R) (m+2); grind)
      (show (0:R)<4*2^(m+1) by have := twoPow (R:=R) (m+1); grind)
    grind

theorem epsBound (m : Nat) {e : R} (eDef : e*16^(m+2) = 1) :
    0 < e ∧ 3*e ≤ 1 ∧ 4^(m+2)*(e*(4*2^(m+1))) < 1 := by
  have b := budgetPow (R:=R) m
  have k := mul_le_mul_of_nonneg_left (fourPow (R:=R) (m+2))
    (show (0:R) ≤ 4*2^(m+1) by have := twoPow (R:=R) (m+1); grind)
  have p := twoPow (R:=R) (m+1)
  have big : (3:R) < 16^(m+2) := by grind
  have ep : 0 < e := by
    apply Classical.byContradiction
    intro bad
    have := mul_le_mul_of_nonneg_left (show e ≤ 0 by grind) (show (0:R) ≤ 16^(m+2) by grind)
    grind
  have j := mul_lt_mul_of_pos_left big ep
  have i := mul_lt_mul_of_pos_left b ep
  grind

theorem atOne (n : Nat) : H n (1:R) = (-1:R)^n := by
  cases n with
  | zero => rw [H,Semiring.pow_zero]; grind
  | succ n => rw [H,Semiring.pow_succ]; grind

theorem control (m : Nat) {t u : R} (l : -1 ≤ t) (h : t ≤ 1)
    (ut : u*2^m=t) : -1 ≤ u ∧ u ≤ 1 := by
  have b := twoPow (R:=R) m
  by_cases k : 0 ≤ u
  · have := mul_le_mul_of_nonneg_left b k
    grind
  · have := mul_le_mul_of_nonneg_left b (show 0 ≤ -u by grind)
    grind

/-- n = m+1, N = m+3, u=t/2^m and e=16^(-(m+2)).
    series a z ws represents g(z) F(z)/z. The cleared identity below
    is equivalent to the target Laplace transform under z=2/(2+r). -/
theorem construction (m : Nat) {t u e a : R} (lo : -1 ≤ t) (hi : t ≤ 1)
    (ut : u*2^m=t) (eDef : e*16^(m+2)=1) (aDef : a=1+(-1:R)^(m+1)*e) :
    0 < a ∧ ∃ ws : List R, ws.length = m+3 ∧ (∀ w ∈ ws, 0 < w) ∧ ws.sum = 1 ∧
      ∀ z, (2-z)*series a z ws = 2-(2-a)*z +
        e*(-2*(1-z)^(m+3)+(2-z)*z^m*(u*(1-z)^2)) := by
  obtain ⟨ep,small,budget⟩ := epsBound m eDef
  have s := sign (R:=R) (m+1)
  have ap : 0 < a := by rcases s with h|h <;> rw [aDef,h] <;> grind
  have ar : 2 ≤ 3*(2-a) := by rcases s with h|h <;> rw [aDef,h] <;> grind
  obtain ⟨l,r⟩ := control m lo hi ut
  have p := twoPow (R:=R) (m+1)
  have h := realize (by grind) (by grind) ap ar (fullBound l r m) budget
  obtain ⟨ws,len,pos,ev,norm⟩ := weights h
  refine ⟨ap,ws,len,pos,?_,?_⟩
  · dsimp only [U] at norm
    rw [atOne] at norm
    have ia := Field.inv_mul_cancel (show a ≠ 0 by grind)
    have v := congrArg (fun y => a⁻¹*y) norm
    grind
  · intro z
    rw [← ev, U]
    have hh := identity (m+1) z
    have v := congrArg (fun y => e*y) hh
    grind

#print axioms construction

/-- Only the control interval and the order are inputs. -/
theorem allOrders (m : Nat) (t : R) (lo : -1 ≤ t) (hi : t ≤ 1) :
    let e : R := ((16:R)^(m+2))⁻¹
    let a : R := 1+(-1:R)^(m+1)*e
    let u : R := t*((2:R)^m)⁻¹
    0 < a ∧ ∃ ws : List R, ws.length = m+3 ∧ (∀ w ∈ ws, 0 < w) ∧ ws.sum = 1 ∧
      ∀ z, (2-z)*series a z ws = 2-(2-a)*z +
        e*(-2*(1-z)^(m+3)+(2-z)*z^m*(u*(1-z)^2)) := by
  have p : (0:R) < 16^(m+2) := by
    have b := budgetPow (R:=R) m
    have h := mul_pos (show (0:R)<4^(m+2) by have := fourPow (R:=R) (m+2); grind)
      (show (0:R)<4*2^(m+1) by have := twoPow (R:=R) (m+1); grind)
    grind
  have ep := Field.inv_mul_cancel (show (16:R)^(m+2) ≠ 0 by grind)
  have tp := Field.inv_mul_cancel (show (2:R)^m ≠ 0 by have := twoPow (R:=R) m; grind)
  exact construction (a:=1+(-1:R)^(m+1)*((16:R)^(m+2))⁻¹)
    (u:=t*((2:R)^m)⁻¹) m lo hi (by rw [Semiring.mul_assoc, tp, Semiring.mul_one]) ep rfl

#print axioms allOrders
end Mixture
