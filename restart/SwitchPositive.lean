import SwitchFull
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {f g u v : R → R} {a b x y c e : R} {n k d : Nat}
open Degree FirstStep Permutations Transient
variable {H : Mat R} {xs ys : List Nat} {p : Nat → R → R} {t r : R} {i : Nat}

open FiniteChain SerialGraph
variable {M : R → R → R}

theorem blockPositive (b : Block R) (ok : Qualified M b)
    (pos : ∀ x ∈ b.rates, 0<x) (s : Edge R) (mem : s ∈ edges b.cost b.rates) :
    0<s.left := pos _ ((edgesSpec ok.1 b.rates ok.2.1 ok.2.2).2 _ mem).2.2

theorem Model.strictBound {p q t : P R} (h : Model M d p q t) (hc : CompleteUnit R)
    (bs : List (Block R)) (ord : bs.Pairwise (fun s u => u.cost<s.cost))
    (mins : ∀ b ∈ bs, Qualified M b) (pos : ∀ b ∈ bs, ∀ x ∈ b.rates, 0<x)
    (ne : 0<weight bs) : 2*weight bs < d := by
  obtain ⟨l,o,v⟩ := flattenSpec bs ord mins
  have j (s : Edge R) (hs : s∈flatten bs) : 0<s.left := by
    obtain ⟨b,hb,k⟩ := List.mem_flatMap.mp hs
    exact blockPositive b (mins _ hb) (pos _ hb) s k
  have z := h.tails hc _ o (fun s hs => (v s hs).1) (le_refl _)
    (fun s hs => ⟨le_of_lt (j s hs),j s hs⟩)
  obtain ⟨s,hs⟩ : ∃ s, s∈flatten bs := by
    cases ae : flatten bs with
    | nil => rw [ae,List.length_nil] at l; omega
    | cons a xs => exact ⟨a,by simp⟩
  rw [←l]
  exact inflections hc (Form.general h.hp) h.hq h.ht h.newton (h.nz hc (v _ hs).1)
    (z.relax (fun _ x => le_of_lt x))

theorem positiveUpper (hc : CompleteUnit R)
    (hH : ∀ i j, Good (H i j)) (nd : xs.Nodup)
    (hp : ∀ i, Good (p i)) (norm : normalized p xs) (ok : Physical H xs p t)
    (bs : List (Block R)) (ord : bs.Pairwise (fun s u => u.cost<s.cost))
    (mins : ∀ b ∈ bs, Qualified (withDelay H xs p t) b)
    (pos : ∀ b ∈ bs, ∀ x ∈ b.rates, 0<x) (ne : 0<weight bs) :
    2*weight bs+2≤xs.length := by
  have := lengthPositive norm
  obtain ⟨_,_,_,m⟩ := physicalModel matrixNewton hH nd hp norm ok
    (show xs.length=xs.length-1+1 by omega)
  have := m.strictBound hc bs ord mins pos ne
  omega

theorem positiveLower (hc : CompleteUnit R) (cp : 0<c) (k : Nat) :
    ∃ (H : Mat R) (xs : List Nat) (p : Nat → R → R) (rs : List R),
      Ready H xs p (2*k+2) ∧ rs.length=k+1 ∧ rs.Pairwise (· < ·) ∧
      (∀ x∈rs, 0<x) ∧
      (∀ x, Min (withDelay H xs p 0) c x ↔ x ∈ rs) ∧
      ∀ e, 0<e → e≠c → ∃ x, Min (withDelay H xs p 0) e x ∧
        ∀ y, Min (withDelay H xs p 0) e y → x=y := by
  let ys := knots R (k+1)
  obtain ⟨l,u,v⟩ := ordered (R:=R) (k+1)
  obtain ⟨a,ap,g⟩ := PaidKnots.prescribed (R:=R) (k+1) false (by simp)
  obtain ⟨h,ws,w,_,_,mins⟩ := g ys l (fun x hx => (v _ hx).1)
  let s := h/c
  have j : s*c=h := Critical.denom cp
  have sp : 0<s := by apply (mul_lt_mul_iff_of_pos_right cp).mp; have := w.price; grind
  let N := 2*k+2
  let H := graph a N
  let p := SerialGraph.fixed ws
  have f : Ready H (states N) p N := by
    have q : 2*(k+1)+false.toNat=N := by simp [N]; omega
    have y := w.physical
    rw [q] at y; exact y
  let rs := ys.map (s*·)
  have size : rs.length=k+1 := by rw [show rs=ys.map (s*·) from rfl,List.length_map]; exact l
  have ord : rs.Pairwise (· < ·) :=
    List.pairwise_map.mpr (u.imp (by intro x y l; exact mul_lt_mul_of_pos_left l sp))
  have pos : ∀ x∈rs, 0<x := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    exact mul_pos sp (v _ hr).1
  have o := f.valid 0 (by grind) (by grind)
  have ready := readySpeed sp f
  let F := withDelay (speedup s H) (states N) p 0
  have opt (r : R) (rp : 0≤r) : Min F c (s*r) ↔ r ∈ ys := by
    unfold F
    rw [equivalent sp o f.distinct f.norm c rp,j]
    have i := mins r
    have q : 2*(k+1)+false.toNat=N := by simp [N]; omega
    simp only [PaidKnots.objective,q,Bool.false_eq_true,false_and,or_false] at i
    exact i
  have iff (x : R) : Min F c x ↔ x ∈ rs := by
    constructor
    · intro m
      let r := x/s
      have z : s*r=x := by have := Critical.denom (x:=x) sp; unfold r; grind
      have rp : 0≤r := by apply (mul_le_mul_iff_of_pos_left sp).mp; have := m.nonneg; grind
      exact List.mem_map.mpr ⟨r,(opt r rp).mp (z.symm ▸ m),z⟩
    intro m
    obtain ⟨r,h,rfl⟩ := List.mem_map.mp m
    exact (opt r (le_of_lt (v _ h).1)).mpr h
  refine ⟨_,_,_,rs,ready,size,ord,pos,iff,?_⟩
  intro e ep ne
  have good := ready.valid 0 (by grind) (by grind)
  obtain ⟨x,xm⟩ := attained hc ready.smoothH ready.distinct ready.smoothP ready.norm good ep
  refine ⟨x,xm,fun y ym => exclusive ?_ size ⟨cp,ord,fun r hr => (iff r).mpr hr⟩ ep ne xm ym⟩
  intro bs b t
  have := upper hc ready.smoothH ready.distinct ready.smoothP ready.norm good bs b t
  rw [ready.length] at this
  unfold N at this
  omega

#print axioms positiveUpper
#print axioms positiveLower
end Switch
