import OpticFloor
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Short.RI Short.Vol Correct.Barrier
/-- Complex integrated differential identity. Derivatives specified only
    in the interior; the primitives retain both endpoint values. -/
def CP (L : R) (F f : R → C R) :=
  ∃ a b, Pr L (fun t => (F t).re) a ∧ Pr L (fun t => (F t).im) b ∧
    ∀ t,0<t → t<L → (f t).re=a t ∧ (f t).im=b t
variable {F G f g : R → C R}
namespace CP
theorem change (p : CP L F f) (e : ∀ t,0<t → t<L → f t=g t) : CP L F g := by
  obtain ⟨a,b,m,n,i⟩ := p
  exact ⟨a,b,m,n,fun t l h => by rw [←e t l h];exact i t l h⟩
theorem const (hc : CompleteUnit R) (z : C R) : CP L (fun _ => z) (fun _ => real 0) :=
  ⟨_,_,Pr.const hc z.re,Pr.const hc z.im,fun _ _ _ => ⟨rfl,rfl⟩⟩
theorem scalar (hc : CompleteUnit R) {a b : R → R} (p : Pr L a b) :
    CP L (fun t => real (a t)) (fun t => real (b t)) :=
  ⟨_,_,p,Pr.const hc 0,fun _ _ _ => ⟨rfl,rfl⟩⟩
theorem plus (p : CP L F f) (q : CP L G g) (hc : CompleteUnit R) :
    CP L (fun t => F t+G t) (fun t => f t+g t) := by
  obtain ⟨a,b,u,v,m⟩ := p
  obtain ⟨c,d,i,j,n⟩ := q
  refine ⟨_,_,u.plus i hc,v.plus j hc,?_⟩
  intro t l h
  obtain ⟨e,k⟩ := m t l h
  obtain ⟨y,z⟩ := n t l h
  simp only [addRe,addIm,e,k,y,z] <;> grind
theorem minus (p : CP L F f) (q : CP L G g) (hc : CompleteUnit R) :
    CP L (fun t => F t-G t) (fun t => f t-g t) := by
  obtain ⟨a,b,u,v,m⟩ := p
  obtain ⟨c,d,i,j,n⟩ := q
  refine ⟨_,_,u.minus i hc,v.minus j hc,?_⟩
  intro t l h
  obtain ⟨e,k⟩ := m t l h
  obtain ⟨y,z⟩ := n t l h
  simp only [subRe,subIm,e,k,y,z] <;> grind
theorem times (p : CP L F f) (q : CP L G g) (hc : CompleteUnit R) :
    CP L (fun t => F t*G t) (fun t => f t*G t+F t*g t) := by
  obtain ⟨a,b,u,v,m⟩ := p
  obtain ⟨c,d,i,j,n⟩ := q
  refine ⟨_,_,(u.product i hc).minus (v.product j hc) hc,(u.product j hc).plus (v.product i hc) hc,?_⟩
  intro t l h
  obtain ⟨e,k⟩ := m t l h
  obtain ⟨y,z⟩ := n t l h
  simp only [addRe,addIm,mulRe,mulIm,e,k,y,z,flux] <;> grind
theorem unique (p : CP L F (fun t => G t*F t)) (hc : CompleteUnit R) (l : 0≤L)
    (m : ∀ t,0<t → t<L → 0≤(G t).re) (q : F L=real 0) : F 0=real 0 := by
  obtain ⟨_,_,a,b,i⟩ := p
  have y := riseOpen hc ((a.product a hc).plus (b.product b hc) hc) (le_refl _) l (le_refl _) (by
    intro t j k
    obtain ⟨u,v⟩ := i t j k
    have h := mul_nonneg (m t j k) (show 0≤(F t).re^2+(F t).im^2 by
      have := sq_nonneg (a:=(F t).re);have := sq_nonneg (a:=(F t).im);grind)
    rw [mulRe] at u;rw [mulIm] at v
    unfold flux;rw [←u,←v];grind)
  rw [q,realRe,realIm] at y
  have := sq_nonneg (a:=(F 0).re)
  have := sq_nonneg (a:=(F 0).im)
  have zer (a : R) (h : a^2≤0) : a=0 := by
    by_cases i : 0<a
    · have := square i;grind
    by_cases j : a<0
    · have := square (show 0< -a by grind);grind
    grind
  have e := zer (F 0).re (by grind)
  have j := zer (F 0).im (by grind)
  apply Bridge.ext <;> simp only [realRe,realIm] <;> grind
end CP
#print axioms CP.unique
end Optical
