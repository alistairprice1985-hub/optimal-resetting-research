import CorrectMatch
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Coexist
variable {H D B g u v w y : R} {F G M : Windows R}

structure Bands (F G M : Windows R) (side : R → Prop) : Prop where
  first : Regular F
  last : Regular G
  image : Late (fun i => ∀ y, Inside 1 y → ∀ x z, Inside 1 x → Inside 1 z →
    ∃ r s, 0 ≤ r ∧ r < s ∧ side r ∧ M i y r=F i y x ∧ M i y s=G i y z)
  outside : Late (fun i => ∀ y, Inside 1 y → ∀ r, 0 ≤ r →
    ∃ t, Inside 1 t ∧ (F i y t ≤ M i y r ∨ G i y t ≤ M i y r))

def Shares (M : Windows R) (side : R → Prop) := Late (fun i =>
  ∃ y r s, 0 < y ∧ y < 1 ∧ 0 ≤ r ∧ r < s ∧ side r ∧ M i y r=M i y s ∧
    ∀ t, 0 ≤ t → M i y r ≤ M i y t)

theorem Bands.tie {side : R → Prop} (h : Bands F G M side) (hc : CompleteUnit R)
    (l : Late (fun i => Wins (F i) (G i) 0)) (r : Late (fun i => Wins (G i) (F i) 1)) :
    Shares M side := by
  apply ((tieLate hc h.first h.last l r).and (h.image.and h.outside)).imp
  rintro i ⟨⟨y,x,z,yp,yu,xj,zj,eq,m⟩,e,f⟩
  have j : Inside 1 y := ⟨le_of_lt yp,le_of_lt yu⟩
  obtain ⟨r,s,rp,t,a,b,c⟩ := e y j x z xj zj
  refine ⟨y,r,s,yp,yu,rp,t,a,by rw [b,c,eq],?_⟩
  intro u v
  obtain ⟨w,hj,q⟩ := f y j u v
  have := m w hj
  grind

theorem positive (hc : CompleteUnit R) (hp : 0<H) (dp : 0<D) (bp : 0<B) (gp : 0<g)
    (super : 16*D^2*g<B*H^4) :
    ∃ u v, 0 < u ∧ u < v ∧ D*v<H ∧
      ∀ F G M : Windows R, Bands F G M (fun r => 0<r) →
      Two F G 0 H D B g u → Two F G 1 H D B g v → Shares M (fun r => 0<r) := by
  obtain ⟨u,v,p,k,t,_,l,r⟩ := brackets (k:=4) (B:=B) hp dp gp (by grind)
  refine ⟨u,v,p,k,t,fun _ _ _ h a b => h.tie hc
    ((compete p bp gp a).1 l) ((compete (lt_trans p k) bp gp b).2 r)⟩

structure Ends (F G : Windows R) (y H D g v w : R) where
  z : R
  highMin : 2*g*z=H-D*v
  left : Fits F y (fun _ => -w) 0
  right : Fits G y (fun t => -peak H D g t v) z

theorem ends (gp : 0<g) (h : Ends F G y H D g v w) :
    ((H-D*v)^2<4*g*w → Late (fun i => Wins (F i) (G i) y)) ∧
    (4*g*w<(H-D*v)^2 → Late (fun i => Wins (G i) (F i) y)) := by
  have b : 0 < 4*g := by grind
  have l := highId H D g v h.z
  rw [h.highMin] at l
  constructor
  · intro j
    exact wins h.left h.right zero_lt_one b (s:=w) (t:=(H-D*v)^2) (by grind)
      (fun x => by rw [highId];exact sq_nonneg) (by grind)
  intro j
  exact wins h.right h.left b zero_lt_one (s:=(H-D*v)^2) (t:=w) (by grind)
    (fun x => by grind) (by grind)

theorem straddle {a b c : R} (ap : 0<a) (bp : 0<b) (gap : b<a*c) :
    ∃ u v, 1<a*v ∧ v<u ∧ b*v<c ∧ c<b*u := by
  let x := a⁻¹
  let y := b⁻¹*c
  have e : a*x=1 := Field.mul_inv_cancel (by grind)
  have f : b*y=c := by unfold y;rw [←Semiring.mul_assoc,Field.mul_inv_cancel (by grind)];grind
  have h : x<y := by
    apply (mul_lt_mul_iff_of_pos_left (mul_pos ap bp)).mp
    rw [show a*b*x=b*(a*x) by grind, e,Semiring.mul_assoc,f];grind
  obtain ⟨d,p,j,_⟩ := smaller (show 0<y-x by grind) (show 0<y-x by grind)
  have m := mul_pos ap p
  have n := mul_lt_mul_of_pos_left j bp
  refine ⟨y+1,x+d,by grind,by grind,by grind,by grind⟩

theorem endpoint (hc : CompleteUnit R) (hp : 0<H) (dp : 0<D) (bp : 0<B) (gp : 0<g)
    (super : 64*D^2*g<3*B*H^4) :
    ∃ v w₁ w₂, 0<v ∧ D*v<H ∧ 1<3*v^2*B*w₂ ∧ w₂<w₁ ∧
      ∀ F G M : Windows R, Bands F G M (fun r => r=0) →
      Ends F G 0 H D g v w₁ → Ends F G 1 H D g v w₂ → Shares M (fun r => r=0) := by
  obtain ⟨u,v,p,k,t,_,_,r⟩ := brackets hp dp gp super
  have j := lt_trans p k
  have a : 0 < 3*v^2*B := by have := mul_pos (mul_pos j j) bp;grind
  obtain ⟨x,y,h,i,l,s⟩ := straddle a (show 0<4*g by grind) r
  exact ⟨v,x,y,j,t,h,i,fun _ _ _ b m n => b.tie hc ((ends gp m).1 s) ((ends gp n).2 l)⟩

#print axioms positive
#print axioms endpoint
end Correct
