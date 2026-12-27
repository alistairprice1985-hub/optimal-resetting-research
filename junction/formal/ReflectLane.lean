import ReflectVariation
import ReflectConvex
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Reflect
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {j i n m k l : Nat} {f g F G U J : R → R}
open Moments Short


def Twice (f g : R → R) := ∃ v, D f v ∧ v 0=0 ∧ D v g

theorem Twice.scale (d₀ : Twice f g) (a:R) :
    Twice (fun x => a*f x) (fun x => a*g x) := by
  obtain ⟨v,p,h,u⟩ := d₀
  exact ⟨fun x => a*v x,((D.const _).mul p).eq (by intros;grind),by grind,
    ((D.const _).mul u).eq (by intros;grind)⟩

theorem Twice.plus (d₀ : Twice f g) (e₀ : Twice F G) :
    Twice (fun x => f x+F x) (fun x => g x+G x) := by
  obtain ⟨v,p,h,u⟩ := d₀
  obtain ⟨w,m,a,k⟩ := e₀
  exact ⟨_,p.add m,by grind,u.add k⟩

def lift (f : Nat → R → R) (n : Nat) (z:R) := fall R n*f (n-1) z
def Lane (f : Nat → R → R) := ∀ n, Twice (f n) (lift f n)

variable {T₀ V₀ : Nat → R → R}

theorem Lane.lifted (p : Lane T₀) : Lane (lift T₀) :=
  fun n => (p (n-1)).scale (fall R n)

theorem Lane.scaled (p : Lane T₀) (a:R) : Lane (fun n x => a*T₀ n x) := by
  intro n
  have h := (p n).scale a
  rw [show lift (fun m x => a*T₀ m x) n=(fun x => a*lift T₀ n x) by
    funext x;unfold lift;grind]
  exact h

theorem Lane.add (p : Lane T₀) (q : Lane V₀) : Lane (fun n x => T₀ n x+V₀ n x) := by
  intro n
  rw [show lift (fun m x => T₀ m x+V₀ m x) n=(fun x => lift T₀ n x+lift V₀ n x) by
    funext x;unfold lift;grind]
  exact (p n).plus (q n)

theorem Lane.tower (p : Lane T₀) (h : ∀ x, 0<T₀ 0 x) : Tower T₀ := by
  refine ⟨h,?_⟩
  intro n
  obtain ⟨v,d,z,e⟩ := p (n+1)
  exact ⟨v,_,fallPos n,d,z,e⟩

def wave (c : R) (n:Nat) (x:R) := (c+x)^(2*n)+(c-x)^(2*n)

theorem waveLane (c:R) : Lane (wave c) := by
  intro n
  cases n with
  | zero =>
    have a : wave c 0=(fun _ => 1+1) := by funext x;unfold wave;rw [Nat.mul_zero,Semiring.pow_zero,Semiring.pow_zero]
    have b₀ : lift (wave c) 0=(fun _ => 0) := by
      funext x;unfold lift fall;rw [Semiring.natCast_zero];grind
    rw [a,b₀];exact ⟨_,D.const _,rfl,D.const _⟩
  | succ n =>
    let m := 2*n
    let u := fun x:R => c+x
    let v := fun x:R => c-x
    have pu : D u (fun _ => 1) := ((D.const c).add D.id).eq (by intros;grind)
    have pv : D v (fun _ => -1) := ((D.const c).sub D.id).eq (by intros;grind)
    have k : wave c (n+1)=(fun x => u x^(m+1+1)+v x^(m+1+1)) := by
      funext x;unfold wave;rw [show 2*(n+1)=m+1+1 by unfold m;omega]
    rw [k]
    refine ⟨fun x => ((m+1+1:Nat):R)*(u x^(m+1)-v x^(m+1)),?_,?_,?_⟩
    · exact ((dpow pu (m+1)).add (dpow pv (m+1))).eq (by intros;grind)
    · unfold u v;dsimp only;rw [show c+(0:R)=c-0 by grind];grind
    apply ((D.const ((m+1+1:Nat):R)).mul ((dpow pu m).sub (dpow pv m))).eq
    intro x _
    unfold lift fall u v wave m
    rw [show n+1-1=n by omega]
    simp only [Semiring.natCast_succ,Semiring.natCast_mul]
    grind
#print axioms waveLane
end Reflect
