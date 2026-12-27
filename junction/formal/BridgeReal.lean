import BridgeFamily
import MomentsRenewal
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {f df : Map R} {m : Nat → R → R}

theorem axisDer {F D : R → R}
    (v : ∀ x, 0 < x → ∃ U, Cont U x 0 ∧ Near x 0 (fun i _ =>
      F i=F x+(i-x)*(D x+(i-x)*U i 0))) : Moments.Der F D := by
  classical
  intro x hx
  obtain ⟨U,c,a⟩ := v x hx
  obtain ⟨b,p,l,r⟩ := bound (U x 0)
  obtain ⟨d,q,h⟩ := (a.and (c.lower l)).and (c.upper r)
  let W : Fn R := fun _ t => if -d<t ∧ t<d then U (x+t) 0 else 0
  have aux : ∀ t, -d<t → t<d →
      F (x+t)=F x+(x+t-x)*(D x+(x+t-x)*U (x+t) 0) ∧
      -b<U (x+t) 0 ∧ U (x+t) 0<b := by
    intro t ht th
    obtain ⟨⟨k,s⟩,v⟩ := h (x+t) 0 (by unfold Close; grind) (center q _)
    exact ⟨k,s,v⟩
  refine ⟨d,q,W,⟨b,p,?_⟩,?_⟩
  · intro y t _ _ _ _
    unfold W
    split
    · next e =>
      have a := (aux t e.1 e.2).2
      exact ⟨le_of_lt a.1,le_of_lt a.2⟩
    grind
  intro t l r
  unfold W
  rw [if_pos ⟨l,r⟩]
  have e := (aux t l r).1
  rw [show x+t-x=t by grind] at e
  exact e

theorem realRestriction (h : ∀ x, 0 < x → Deriv f (real x) (df (real x))) :
    Moments.Der (fun x => (f (real x)).re) (fun x => (df (real x)).re) ∧
    Moments.Der (fun x => (f (real x)).im) (fun x => (df (real x)).im) := by
  have l : ∀ x, 0 < x → ∃ g, Smooth0 g (real x) ∧ Near x 0 (fun i _ =>
      f (real i)=f (real x)+real (i-x)*(df (real x)+real (i-x)*g (real i))) := by
    intro x p
    obtain ⟨F,e,s,t⟩ := h x p
    obtain ⟨g,w,k⟩ := s
    unfold StepAt at e w
    obtain ⟨d,a,b⟩ := e.and w
    refine ⟨g,k.cont.here,d,a,?_⟩
    intro i j hi _
    obtain ⟨v,r⟩ := b i 0 hi (center a _)
    have q : real i-real x=real (i-x) := by apply ext <;> simp <;> grind
    change f (real i)=f (real x)+(real i-real x)*F (real i) at v
    change F (real i)=F (real x)+(real i-real x)*g (real i) at r
    rw [v,r,t,q]
  constructor <;> apply axisDer <;> intro x p <;> obtain ⟨g,c,d⟩ := l x p
  · refine ⟨Re g,c.1,d.imp ?_⟩
    intro i j h
    dsimp only
    rw [h]
    simp
    unfold Re real
    grind
  refine ⟨Im g,c.2,d.imp ?_⟩
  intro i j h
  dsimp only
  rw [h]
  simp
  unfold Im real
  grind

theorem scaledRestriction (hk : 0 < K) (h : ∀ z, Slit z → Deriv f z (df z))
    (d : Moments.Ladder m (n+1)) (v : ∀ x, 0 < x → f (real (K*x))=real (m 0 x)) :
    ∀ b, 0 < b → real K*df (real (K*b))=real (-(m 1 b)) := by
  let F : Map R := fun z => f (real K*z)
  let D : Map R := fun z => real K*df (real K*z)
  have eq : ∀ x, real K*real x=real (K*x) := by intro x; apply ext <;> simp <;> grind
  have e : ∀ x, 0 < x → Deriv F (real x) (D (real x)) := by
    intro x p
    have q : Slit (real K*real x) := by rw [eq]; exact Or.inl (mul_pos hk p)
    have k : Deriv (fun z => real K*z) (real x) (real K) := by
      have s := (Deriv.const (u:=real x) (real K)).mul Deriv.id
      rw [show real K*real 1+real 0*real x=real K by apply ext <;> simp <;> grind] at s
      exact s
    exact (h _ q).comp k
  obtain ⟨a,b⟩ := realRestriction e
  intro x p
  have r := a.unique (d 0 (by omega)) (fun y t => by unfold F; rw [eq,v y t]; rfl) p
  have j := b.unique (Moments.Der.const 0) (fun y t => by unfold F; rw [eq,v y t]; rfl) p
  unfold D at r j
  rw [eq] at r j
  apply ext
  · rw [r,realRe]
    rw [Semiring.natCast_one]
    grind
  exact j

#print axioms scaledRestriction

end Bridge
