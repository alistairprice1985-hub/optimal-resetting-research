import HighBudget
import HighPath
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper YLow
namespace High
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r t s K a b c A B : R} {n k : Nat} {x y z : Jet R}

variable {P S V W : Nat → R → R} {u v : Block R} {d U T J : R}
variable {M G : Jet R}

/-- U is the modulus of the clearing polynomial, A the sum of the
    majorants for the cleared modes. -/
def DiskArm (r d : R) (x : Jet R) (n : Nat) (U A : R) :=
  ∃ μ p g w f : Nat → R, Mixture r μ w x ∧ Cleared r d μ g p w f n ∧
    U = Count.prod p n ∧ Sum f A

theorem DiskArm.bounds (hd : 0 < d) (hr : d ≤ r) (l : DiskArm r d x n U A) :
    Side d r (90^n) U A x.v ∧ Spectral r x := by
  obtain ⟨μ,p,g,w,f,h,e,rfl,l⟩ := l
  have ⟨q,_,_,bound⟩ := clearedBounds hr hd h e
  have sp := h.spectral (by grind)
  have b := (spectralBounds (by grind) sp).1.nn
  exact ⟨⟨b,q.1,q.2,l.1 0,bound _ l⟩,sp⟩

/-- Combined derivative anchor and growth estimate for J=|Q M|.
    Everything is expressed with nonnegative real majorants at t=|z|.
    The last hypothesis is the triangle inequality on the transfer formula. -/
theorem disk (hd : 0 < d) (small : 16*d ≤ r) (ht : 0 ≤ t) (rad : t ≤ 90*d)
    (hu : Valid r a u) (hv : Valid r b v) (cut : 2*(a+b) = 3)
    (p : Representation r (fullC u v) P)
    (s : Representation r (fullS u v) S) (l : Representation r (via u v) V)
    (w : Representation r (both u v) W)
    (gp : 0 < G.v) (gv : (fullC u v).v = 1+r*G.v)
    (gd : (fullC u v).d = G.v+r*G.d)
    (pa : P 0 r = G.v) (sa : S 0 r = (fullS u v).v)
    (va : V 0 r = (via u v).v) (wa : W 0 r = (both u v).v)
    (e : M = mean r G (fullS u v) (via u v) (both u v) x y)
    (i : DiskArm r d x n U A) (j : DiskArm r d y k T B)
    (tri : J ≤ P 0 t*(U*T)+S 0 t*(A*T)+V 0 t*(B*U)+W 0 t*(t*A*B)) :
    (0 < M.v ∧ M.v ≤ 2*r*M.d ∧ 0 < M.d) ∧
    d*J ≤ 2^64*(36000*r*90^n*90^k)*M.v := by
  have hr : 0 < r := by grind
  have tr : t ≤ 9*r := by grind
  obtain ⟨h1,b1⟩ := i.bounds hd (by grind)
  obtain ⟨h2,b2⟩ := j.bounds hd (by grind)
  have h : Transfer r (a+b) M :=
    ⟨⟨a,b,u,v,G,x,y,hu,hv,rfl,gp,gv,gd,b1,b2,e⟩⟩
  refine ⟨anchor hr h (by grind),?_⟩
  have ⟨u1,u2,u3,u4⟩ := pathGrowth (by grind) hu hv cut p s l w
  have val : M.v = P 0 r+S 0 r*x.v+V 0 r*y.v+W 0 r*(r*x.v*y.v) := by
    rw [pa,sa,va,wa,e]
    simp only [mean,interval,junction,times,rate,YLow.add]; grind
  rw [val]
  exact totalBudget (by grind) (by grind) ht rad h1 h2
    ⟨u1.nn 0 t ht,u1.near 0 t ht tr⟩ ⟨u2.nn 0 t ht,u2.near 0 t ht tr⟩
    ⟨u3.nn 0 t ht,u3.near 0 t ht tr⟩ ⟨u4.nn 0 t ht,u4.near 0 t ht tr⟩ tri

#print axioms disk

end High
