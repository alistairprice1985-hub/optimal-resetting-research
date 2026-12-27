import PaidKnotsPower
import EventPaidModel
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Mixture Universal FiniteChain SerialGraph
namespace PaidKnots
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {n : Nat} {B a e r c : R} {p q : R → R} {ws : List R}

/-- Raw serial transform for arbitrary finite coefficient budget and
a positive perturbation chosen smaller than its inverse budget. -/
theorem synthesize (hp : Norm n B p) (he : 0 < e) (ha : 0 < a)
    (ar : 2 ≤ 3*(2-a)) (ea : a=1-p (-1)*e) (small : e*budget n B < 1) :
    ∃ ws : List R, ws.length=n+1 ∧ (∀ v ∈ ws, 0<v) ∧ ws.sum=1 ∧
    ∀ r : R, 0<r →
      let F := laplace a r (2*(2+r)⁻¹) ws
      0<F ∧ 0<denom n a r*F ∧ (restartMean r F-1)*(denom n a r*F)=e*p r := by
  obtain ⟨H,h,j⟩ := perturb hp
  have b := twoPow (R:=R) (n+1)
  have nn := mul_nonneg (show (0:R) ≤ 2^(n+1)-1 by grind) hp.nonneg
  unfold budget at small
  have s := realize nn (show 0 ≤ e by grind) ha ar h (c:=1) (by grind)
  obtain ⟨ws,len,pos,ev,norm⟩ := weights s
  have calcEq (r z : R) (hz : (2+r)*z=2) :
      (2+r)^n*((r+a)-(1+r)*series a z ws)=r*(e*p r) := by
    rw [← ev]
    exact evaluate hz ea (j r z hz)
  refine ⟨ws,len,pos,?_,?_⟩
  · have atZero := calcEq 0 1 (by grind)
    rw [show (2:R)+0=2 by grind, ← ev,norm] at atZero
    have pow := twoPow (R:=R) n
    have k := Field.inv_mul_cancel (show (2:R)^n*a ≠ 0 by
      have := mul_pos (show (0:R)<2^n by grind) ha
      grind)
    change (2:R)^n*((0+a)-(1+0)*(a*ws.sum))=0*(e*p 0) at atZero
    have w := congrArg (fun y => ((2:R)^n*a)⁻¹*y) atZero
    grind
  · intro r hr
    let z := 2*(2+r)⁻¹
    have hz : (2+r)*z=2 := by
      have := Field.inv_mul_cancel (show 2+r ≠ 0 by grind)
      unfold z; grind
    have zp : 0 < z := mul_pos (by grind) (invPos (by grind))
    have ne : ws ≠ [] := by intro h; rw [h] at len; simp at len
    have fp := laplacePos ha hr zp ne pos
    have pp (k : Nat) : 0 < (2+r)^k := by
      induction k with
      | zero => rw [Semiring.pow_zero]; exact zero_lt_one
      | succ k ih => rw [Semiring.pow_succ]; exact mul_pos ih (by grind)
    refine ⟨fp,mul_pos (mul_pos (by grind) (pp n)) fp,meanGap hr fp rfl ?_⟩
    rw [serialEval ha hr hz ws]
    exact calcEq r z hz

/-- Positive-rate information extends at zero even for the large
coefficient budgets used after cancelling a monic denominator. -/
theorem endpoint (hp : Norm n B p) (hb : 0 < B) (ha : 0 < a)
    (sum : ws.sum=1) (law : ∀ r : R, 0<r →
      let F := laplace a r (2*(2+r)⁻¹) ws
      0<F ∧ 0<denom n a r*F ∧ (restartMean r F-1)*(denom n a r*F)=e*p r) :
    (duration a ws-1)*denom n a 0=e*p 0 := by
  have iv := Field.inv_mul_cancel (show B ≠ 0 by grind)
  have ip := invPos hb
  have k := (hp.scale (x:=B⁻¹) (X:=B⁻¹) (by grind) (by grind)).grow
    (show B⁻¹*B ≤ 3 by grind)
  have cancel (y : R) : e*B*(B⁻¹*y)=e*y := by
    rw [show e*B*(B⁻¹*y)=e*(B⁻¹*B)*y by grind,iv,Semiring.mul_one]
  have g := Prescription.extendGap ha sum (e:=e*B) k (by
    intro r hr
    obtain ⟨fp,ap,eq⟩ := law r hr
    exact ⟨fp,ap,eq.trans (cancel (p r)).symm⟩)
  rw [cancel] at g
  unfold denom
  rw [show (0:R)+a=a by grind,show (2:R)+0=2 by grind]
  exact g

theorem shiftIdentity {M D F pval : R}
    (active : (M-1)*(D*F)=e*(pval-c*D)) (rel : M*(r*F)=1-F) :
    ((1+r*(e*c))*M-(1-e*c))*(D*F)=e*pval := by
  have := congrArg (fun x => e*c*D*x) rel
  grind

theorem laplaceBase (ha : 0 < a) (ws : List R) :
    laplace a 0 (2*(2+0)⁻¹) ws = ws.sum := by
  have h : (2:R)*(2+0)⁻¹=1 := by
    rw [show (2:R)+0=2 by grind,Field.mul_inv_cancel (by grind)]
  have k : a*(0+a)⁻¹=1 := by
    rw [show 0+a=a by grind,Field.mul_inv_cancel (by grind)]
  induction ws with
  | nil => rw [laplace,List.sum_nil]
  | cons w ws ih =>
    rw [laplace,List.sum_cons]
    split
    · have e : ws=[] := by simpa using ‹ws.isEmpty=true›
      rw [e,List.sum_nil,k]; grind
    · rw [ih,h]; grind

/-- The clearing factor D times the absorption transform is one
polynomial on the entire nonnegative axis, including zero. -/
theorem clearing (ha : 0 < a) (l : ws.length=n+1) :
    ∃ A : R → R, Critical.Expr A ∧ ∀ r : R, 0 ≤ r →
      A r = denom n a r*laplace a r (2*(2+r)⁻¹) ws := by
  induction n generalizing ws with
  | zero =>
    cases ws with
    | nil => simp at l
    | cons w ws =>
      have e : ws=[] := by simpa using l
      subst ws
      refine ⟨_,Critical.Expr.const (a*w),?_⟩
      intro r hr
      have iv := Field.inv_mul_cancel (show r+a ≠ 0 by grind)
      simp only [denom,Semiring.pow_zero,laplace,List.isEmpty_nil,if_true]
      grind
  | succ n ih =>
    cases ws with
    | nil => simp at l
    | cons w ws =>
      have k : ws.length=n+1 := by simpa using l
      have ne : ws.isEmpty=false := by cases ws <;> simp_all
      obtain ⟨A,hA,v⟩ := ih k
      have hd : Critical.Expr (denom n a) :=
        (Critical.Expr.id.add (.const a)).mul (((Critical.Expr.const 2).add .id).pow n)
      refine ⟨_,(Critical.Expr.const 2).mul ((hd.mul (.const w)).add hA),?_⟩
      intro r hr
      rw [v r hr,laplace,if_neg (by simp [ne])]
      have iv := Field.inv_mul_cancel (show 2+r ≠ 0 by grind)
      have factor (x : R) :
          denom (n+1) a r*(2*(2+r)⁻¹*x)=2*denom n a r*x := by
        unfold denom
        rw [Semiring.pow_succ]
        rw [show (r+a)*((2+r)^n*(2+r))*(2*(2+r)⁻¹*x)=
          2*((r+a)*(2+r)^n)*x*((2+r)⁻¹*(2+r)) by grind,iv,Semiring.mul_one]
      rw [factor]
      grind

/-- A common clock scale and generator chosen before the normalized
target. The mean overhead is positive and may depend on the leading
coefficient. -/
theorem design (n : Nat) (hb : 0 < B) :
    ∃ a e : R, 0<a ∧ 0<e ∧ ∀ (q : R → R) (c : R),
      0<c → c ≤ 1 → Norm n B (fun r => q r-c*r^(n+1)) →
      q (-1)=(-1:R)^(n+1) →
      let h := price e c*c
      0<h ∧ h<1 ∧ ∃ ws : List R, ws.length=n+1 ∧ (∀ v ∈ ws, 0<v) ∧ ws.sum=1 ∧
      ∃ A : R → R, Critical.Expr A ∧ ∀ r : R, 0 ≤ r → 0<A r ∧
        (withDelay (graph a (n+1)) (states (n+1)) (fixed ws) 0 h r-(1-h))*A r=price e c*q r := by
  classical
  obtain ⟨C,cc,db⟩ := denomBound (R:=R) n
  obtain ⟨e,he,ha,hu,ar,hp⟩ := setup n (show 0 < B+C by grind)
  let a := stage n e
  refine ⟨a,e,ha,he,?_⟩
  intro q c cp cu lead norm
  obtain ⟨pp,hh,hl,bud⟩ := hp c cp cu
  have target := reduce lead cp cu (db a ha hu)
  obtain ⟨ws,len,pos,sum,law⟩ := synthesize target pp ha ar (atMinus he cp norm) bud
  obtain ⟨A,hA,v⟩ := clearing ha len
  refine ⟨hh,hl,ws,len,pos,sum,A,hA,?_⟩
  intro r hr
  rw [v r hr]
  have fixedObj := Upper.uniqueMean ha hr ws ws 0 (Upper.objective a ws ws 0 r)
    (by rw [Prescription.sameWeights]; exact sum)
    (by rw [Prescription.sameWeights]; exact pos)
  rw [Prescription.sameWeights] at fixedObj
  rw [withDelay_eq,fixedMean ha len pos sum 0 hr (fixedObj.mpr rfl)]
  by_cases rz : r=0
  · subst r
    have eq := endpoint target (by grind) ha sum law
    have dp : 0 < denom n a 0 := by
      unfold denom
      rw [show (2:R)+0=2 by grind]
      have t := twoPow (R:=R) n
      exact mul_pos (by grind) (by grind)
    rw [laplaceBase ha,sum,Semiring.mul_one]
    refine ⟨dp,?_⟩
    simp only [Upper.objective,Prescription.sameWeights,if_true]
    grind
  · have rp : 0 < r := by grind
    let F := laplace a r (2*(2+r)⁻¹) ws
    obtain ⟨fp,ap,eq⟩ := law r rp
    have iv := Field.inv_mul_cancel (show r*F ≠ 0 by
      have := mul_pos rp (show 0<F from fp); grind)
    have rel : restartMean r F*(r*F)=1-F := by
      rw [restartMean,Semiring.mul_assoc,iv,Semiring.mul_one]
    refine ⟨ap,?_⟩
    simp only [Upper.objective,Prescription.sameWeights,if_neg rz]
    exact shiftIdentity eq rel

#print axioms synthesize
#print axioms endpoint
#print axioms design
end PaidKnots
