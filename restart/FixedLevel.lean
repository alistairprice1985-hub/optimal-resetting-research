import FixedSites
import DelayExtrema
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper Mixture Critical
namespace Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {d m n : Nat} {B C D a x y : R} {p q f g : R → R}
open FirstStep Transient Degree
variable {δ A r t : R}
variable {w h c : R} {u : Nat → R} {xs : List R} {z : Bool}

theorem dropOne (j : Bound (n+1) B p) (l : -1 ≤ a) (r : a ≤ 1) :
    ∃ q, Bound n (((n:R)+1)*B) q ∧ ∀ x, p x=p a+(x-a)*q x := by
  have jb := j
  obtain ⟨v,f,_,_,b,e⟩ := j
  have t := atUnit b l r
  induction n generalizing p B v f with
  | zero =>
    obtain ⟨u,_,_,id⟩ := b
    refine ⟨_,Universal.constant 0 t.1 t.2,?_⟩
    intro x; rw [e x,e a,id x,id a]; grind
  | succ n ih =>
    obtain ⟨v',y,u,vv,by',ey⟩ := b
    obtain ⟨s,bs,is⟩ := ih (p:=f) (f:=y) (v:=v') (B:=B)
      ⟨_,_,u,vv,by',ey⟩ u vv by' ey (atUnit by' l r)
    have := bpos by'
    rw [Semiring.natCast_succ] at t ⊢
    exact ⟨fun x => f a+x*s x,⟨_,_,t.1,t.2,mono bs (by grind),fun _ => rfl⟩,
      fun x => by rw [e x,e a,is x]; grind⟩

def delayed (d : Nat) (δ : R) (u : Nat → R) (h : R) :=
  FiniteChain.withDelay (H d δ) (states d) (fun i _ => u i) 0 h

def Targets (d : Nat) (δ : R) (u : Nat → R) (h m : R) (xs : List R) (z : Bool) :=
  ∀ r, 0 ≤ r → m ≤ delayed d δ u h r ∧ (delayed d δ u h r=m ↔ desired xs z r)

def Reach (d : Nat) (δ A h m : R) (xs : List R) (z : Bool) :=
  ∃ u, Near d u A ∧ FiniteChain.Physical (H d δ) (states d) (fun i _ => u i) 0 ∧
    Targets d δ u h m xs z

theorem link (s : Safe d δ) (j : Near d u A) (v : Response d δ u f)
    (hr : 0 ≤ r) (b : 0 < bot f (chart r)) (h c : R) :
    (delayed d δ u h r-(1+c-h))*bot f (chart r) =
      -c+((1+2*c)*chart r-c)*f (chart r)+h*(1+r) := by
  rw [delayed,FiniteChain.withDelay_eq]
  change ((1+r*h)*mean d δ u r-_) * _ = _
  rw [responseMean s j v hr b,compact]
  have j1 := denom (x:=top f (chart r)) b
  have id : ((1+r*h)*(top f (chart r)/bot f (chart r))-(1+c-h))*bot f (chart r)=
    (1+r*h)*top f (chart r)-(1+c-h)*bot f (chart r) := by
      have := congrArg ((1+r*h)*·) j1; grind
  rw [id]
  have := congrArg (·*(h*f (chart r))) (chartInfo hr).1
  unfold top bot
  grind

def Small (n : Nat) (δ A B : R) :=
  ∀ (p : R → R) (a c h : R), Bound (n+1) B p → -1 ≤ a → a ≤ 1 →
    1 ≤ 2*(1+2*c) → (1+2*c)*a=c → p a = -c →
    ∃ u f, Near (n+1) u A ∧ (∀ r, 0 ≤ r → 0 < bot f (chart r) ∧
      (delayed (n+1) δ u h r-(1+c-h))*bot f (chart r) = p (chart r)+h*(1+r))

theorem available (s : Safe (n+1) δ) (a : 0 < A) : ∃ B, 0 < B ∧ Small n δ A B := by
  obtain ⟨w,wp,j,v⟩ := realize s a
  obtain ⟨B,b,t⟩ := tiny (2*((n:R)+1)) wp
  refine ⟨B,b,?_⟩
  intro p x c h bound l r lo e val
  obtain ⟨g,y,k⟩ := dropOne bound l r
  obtain ⟨cp,i,z⟩ := node lo
  have w' := Universal.times y (show -2 ≤ (1+2*c)⁻¹ by grind) z
  have u := mono w' (show _ ≤ w by grind)
  obtain ⟨q,m,vq⟩ := v _ u
  refine ⟨q,fun x => (1+2*c)⁻¹*g x,m,?_⟩
  intro R' hr
  have t1 := chartInfo hr
  have k1 := (positive u j (t:=chart R') (by grind) (by grind)).2
  refine ⟨k1,?_⟩
  rw [link s m vq hr k1,k,val]
  have inv := Field.mul_inv_cancel (show 1+2*c ≠ 0 by grind)
  have := congrArg (· * ((1+2*c)⁻¹*g (chart R'))) e
  have := congrArg (· * ((chart R'-x)*g (chart R'))) inv
  grind
end Fixed
