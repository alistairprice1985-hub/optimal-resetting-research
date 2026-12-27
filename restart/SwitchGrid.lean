import SwitchMatch
import FixedUniform
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.Design
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b x y c e : R} {n k d : Nat}
open FirstStep
variable {X Y : Nat → R} {is : List Nat} {i : Nat} {r s h m : R}
variable {B D τ H : R} {S T : R → Prop} {z : Bool}

structure Site (R : Type) where
  id : Nat
  c : R
  a : R
  cut : R

variable {j : Site R} {xs ys : List (Site R)}
def Site.mass (j : Site R) := j.c*j.a
def Site.steep (j : Site R) := j.c/j.a
def mass (xs : List (Site R)) := total xs Site.mass
def steep (xs : List (Site R)) := total xs Site.steep
def ids (xs : List (Site R)) := xs.map Site.id
def costs (xs : List (Site R)) := xs.map Site.c
def extra (z : Bool) (B τ : R) := if z then 4*B*τ else 0

structure Valid (j : Site R) : Prop where
  cp : 0<j.c
  ap : 0<j.a

def ValidList (xs : List (Site R)) := ∀ j ∈ xs, Valid j

theorem Valid.mp (h : Valid j) : 0<j.mass := mul_pos h.cp h.ap

theorem Valid.sp (h : Valid j) : 0<j.steep := by
  have := mul_pos h.cp (inv_pos_iff.mpr h.ap)
  rw [Site.steep,Field.div_eq_mul_inv]; exact this

theorem Valid.sc (h : Valid j) : j.steep*j.a=j.c := denom h.ap

theorem ValidList.massNN (v : ValidList xs) : 0≤mass xs := by
  induction xs with
  | nil => exact le_refl _
  | cons j ys ih =>
    have := ih (fun _ l => v _ (by simp [l]))
    have := (v j (by simp)).mp
    change 0 ≤ j.mass+mass ys
    grind

theorem ValidList.steepNN (v : ValidList xs) : 0≤steep xs := by
  induction xs with
  | nil => exact le_refl _
  | cons j ys ih =>
    have := ih (fun _ l => v _ (by simp [l]))
    have := (v j (by simp)).sp
    change 0 ≤ j.steep+steep ys
    grind

def Cap (T : R → Prop) (p : R) (cs : List R) :=
  (∃ t, 0<t ∧ ∀ x, 0≤x → x≤t → T x) ∧
  ∀ c∈cs, ∀ x, 0≤x → T x → 1000000*p*x ≤ c

structure Level (T : R → Prop) (p H τ : R) (j : Site R) (xs : List (Site R)) : Prop extends Valid j where
  dp : 0<j.cut
  small : 1000000*j.cut ≤ j.a
  limit : ∀ x, 0≤x → x≤4*j.a → T x
  late : ∀ x, 0≤x → T x → 1000000*p*x ≤ j.c
  early : 1000000*(mass xs+H) ≤ j.c*j.cut
  little : τ < j.a
  order : ∀ c∈costs xs, j.c≤c
  tag : j.id=xs.length

inductive Plan (H τ : R) : (R → Prop) → R → List (Site R) → Prop
| nil (T : R → Prop) (p : R) : Plan H τ T p []
| next {T : R → Prop} {p : R} {j : Site R} {xs : List (Site R)}
    (head : Level T p H τ j xs) (rest : Plan H τ (fun r => r≤j.cut) (p+j.steep) xs) :
    Plan H τ T p (j::xs)

theorem Plan.info {p : R} (h : Plan H τ T p xs) :
    ValidList xs ∧ (∀ j∈xs, τ<j.a ∧ j.id<xs.length) ∧ (ids xs).Nodup := by
  induction h with
  | nil => simp [ValidList,ids]
  | @next T p j xs a _ ih =>
    obtain ⟨v,l,n⟩ := ih
    have t := a.tag
    refine ⟨?_,?_,List.nodup_cons.mpr ⟨?_,n⟩⟩
    · intro b h
      rcases List.mem_cons.mp h with rfl|k
      · exact a.toValid
      exact v _ k
    · intro b h
      rw [List.length_cons]
      rcases List.mem_cons.mp h with rfl|k
      · exact ⟨a.little,by omega⟩
      exact ⟨(l _ k).1,by have := (l _ k).2; omega⟩
    intro h
    obtain ⟨b,m,e⟩ := List.mem_map.mp h
    have := (l _ m).2
    omega

theorem extraNN (z : Bool) (b : 0<B) (u : 0<τ) : 0≤extra z B τ := by
  unfold extra
  have := mul_pos b u; split <;> grind

theorem build (z : Bool) (b : 0<B) (cs : List R)
    (pos : ∀ c∈cs, 0<c) (ord : cs.Pairwise (· ≤ ·))
    (cap : Cap T m cs) (mp : 0≤m) (dp : 0<D) (ap : 0<a) :
    ∃ (xs : List (Site R)) (τ : R), costs xs=cs ∧ 0<τ ∧ τ<a ∧
    mass xs+extra z B τ<D ∧ Plan (extra z B τ) τ T m xs := by
  induction cs generalizing T m D a with
  | nil =>
    obtain ⟨τ,u,v,w⟩ := Fixed.tiny2 1 (4*B) ap dp
    refine ⟨[],τ,rfl,u,by grind,?_,.nil _ _⟩
    change 0+extra z B τ<D
    unfold extra; split <;> grind
  | cons c cs ih =>
    obtain ⟨⟨t,tp,l⟩,future⟩ := cap
    have cp := pos c (by simp)
    obtain ⟨cl,or⟩ := List.pairwise_cons.mp ord
    obtain ⟨s,sp,up,budget⟩ := Fixed.tiny2 4 (2*c) tp dp
    have pp := mul_pos cp (inv_pos_iff.mpr sp)
    have st : 0<m+c/s := by rw [Field.div_eq_mul_inv]; grind
    obtain ⟨d,dl,du,cliff⟩ := Fixed.tiny2 1000000 (1000000*(m+c/s)) sp cp
    obtain ⟨v,vp,vD,cv⟩ := Fixed.tiny2 2 1000000 dp (mul_pos cp dl)
    obtain ⟨y,yp,ya,ys⟩ := smaller ap sp
    have p : Cap (fun r => r≤d) (m+c/s) cs := by
      refine ⟨⟨d,dl,fun _ _ h => h⟩,?_⟩
      intro e he x _ hx
      have := mul_le_mul_of_nonneg_left (show x≤d from hx) (le_of_lt st)
      have := cl e he; grind
    obtain ⟨xs,τ,e,tp',tu,mn,q⟩ := ih (fun _ u => pos _ (by simp [u])) or p (le_of_lt st) vp yp
    let j : Site R := ⟨xs.length,c,s,d⟩
    have level : Level T m (extra z B τ) τ j xs := by
      refine ⟨⟨cp,sp⟩,dl,by change 1000000*d≤s; grind,?_,future c (by simp),?_,lt_trans tu ys,?_,rfl⟩
      · intro x xp xu
        exact l _ xp (le_trans xu (show 4*s≤t by grind))
      · change 1000000*(mass xs+extra z B τ) ≤ c*d; grind
      rw [e]; exact cl
    exact ⟨j::xs,τ,congrArg (c::·) e,tp',lt_trans tu ya,
      by change c*s+mass xs+extra z B τ<D; grind,.next level q⟩

#print axioms build
end Switch.Design
