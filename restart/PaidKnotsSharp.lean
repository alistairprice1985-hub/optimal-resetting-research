import PaidKnots
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper FiniteChain SerialGraph Transient Degree FirstStep
namespace PaidKnots
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {N : Nat} {a h : R} {ws : List R}

/-- Lower bound for any physical competitor at the specified control.
No smoothness in the control, full support or nonconstancy assumption
is needed. The listed minima can be at different levels. -/
theorem count (hc : CompleteUnit R)
    (H : Mat R) (xs : List Nat) (nd : xs.Nodup)
    (p : Nat → R → R) (t : R) (mass : avg xs (fun i => p i t) (fun _ => 1)=1)
    (ok : Physical H xs p t) (hh : 0<h)
    (ks : List R) (distinct : ks.Nodup)
    (mins : ∀ x ∈ ks, 0<x ∧ Critical.LocalMin (withDelay H xs p t h) x)
    (z : Bool) (ep : z=true → Critical.LocalMin (withDelay H xs p t h) 0) :
    2*ks.length+z.toNat ≤ xs.length := by
  let G : Mat R := fun i j _ => H i j t
  let v := fun i (_ : R) => p i t
  have norm : normalized v xs := by
    intro y
    rw [blendTotal]
    exact mass
  have valid : Physical G xs v t := ⟨ok.escape,ok.row,ok.mass⟩
  have same (x : R) : withDelay G xs v t h x = withDelay H xs p t h x := by
    have eb : B G xs (Permutations.terms R xs) v t x =
        B H xs (Permutations.terms R xs) p t x := by
      unfold B
      rw [blendTotal,blendTotal]
      apply congrTotal
      intro i _
      change p i t * column G _ _ i t x = _
      congr 1
      unfold column
      rw [blendTotal,blendTotal]
      apply congrTotal
      intro m _
      dsimp only
      congr 1
      unfold subpiece
      apply prodAgree
      intro j _
      unfold replace; split <;> rfl
    unfold withDelay A
    rw [eb,valueAt,valueAt]
    rfl
  have eq : withDelay G xs v t h = withDelay H xs p t h := funext same
  obtain ⟨js,o,l,m⟩ := orderedList distinct
  have endp : z.toNat=0 ∨ (z.toNat=1 ∧ Critical.LocalMin (withDelay G xs v t h) 0) := by
    rw [eq]
    cases z with
    | false => exact .inl rfl
    | true => exact .inr ⟨rfl,ep rfl⟩
  have b := delayedLocalMinima hc G (fun _ _ => Good.const _) xs nd v
    (fun _ => Good.const _) norm t valid h hh js o
    (by rw [eq]; exact fun x hx => mins x ((m x).mp hx)) _ endp
  rw [l] at b
  exact b

theorem Witness.count (w : Witness N a h ws) (hc : CompleteUnit R)
    (ks : List R) (distinct : ks.Nodup)
    (mins : ∀ x ∈ ks, 0<x ∧ Critical.LocalMin (objective N a h ws) x)
    (z : Bool) (ep : z=true → Critical.LocalMin (objective N a h ws) 0) :
    2*ks.length+z.toNat ≤ N := by
  have norm := w.physical.norm 0
  rw [blendTotal] at norm
  have c := PaidKnots.count hc _ _ w.physical.distinct _ _ norm
    (w.physical.valid 0 (by grind) (by grind)) w.price ks distinct mins z ep
  rw [w.physical.length] at c
  exact c

theorem Witness.local (w : Witness N a h ws) (hc : CompleteUnit R)
    (ks : List R) (distinct : ks.Nodup) (pos : ∀ x ∈ ks, 0 < x)
    (z : Bool) (sat : N=2*ks.length+z.toNat)
    (opt : ∀ x, Sharp.Minimizes (objective N a h ws) x ↔ x ∈ ks ∨ (z=true ∧ x=0)) :
    ∀ x, 0 ≤ x → (Critical.LocalMin (objective N a h ws) x ↔ x ∈ ks ∨ (z=true ∧ x=0)) := by
  have m (x : R) (hx : x ∈ ks) :=
    And.intro (pos x hx) (localOfGlobal ((opt x).mpr (.inl hx)))
  have e (h : z=true) := localOfGlobal ((opt 0).mpr (.inr ⟨h,rfl⟩))
  intro x hx
  refine ⟨?_,fun q => localOfGlobal ((opt x).mpr q)⟩
  intro localx
  by_cases zero : x=0
  · subst x
    have cnt := w.count hc ks distinct m true (fun _ => localx)
    cases z with
    | true => exact .inr ⟨rfl,rfl⟩
    | false => simp only [Bool.toNat_true,Bool.toNat_false] at cnt sat; omega
  · by_cases mem : x ∈ ks
    · exact .inl mem
    · have cnt := w.count hc (x::ks) (List.nodup_cons.mpr ⟨mem,distinct⟩)
        (by
          intro y hy
          rcases List.mem_cons.mp hy with h|h
          · subst y; exact ⟨by grind,localx⟩
          · exact m y h) z e
      rw [List.length_cons] at cnt
      omega

theorem isolated (xs : List R) (x : R) :
    ∃ δ : R, 0<δ ∧ ∀ y ∈ xs, x-δ<y → y<x+δ → y=x := by
  induction xs with
  | nil => exact ⟨1,zero_lt_one,by simp⟩
  | cons z xs ih =>
    obtain ⟨δ,dp,k⟩ := ih
    obtain ⟨u,up,lt,e⟩ : ∃ u : R, 0<u ∧ u<δ ∧ (x-u<z → z<x+u → z=x) := by
      rcases LinearOrder.trichotomy z x with l|s|r
      · obtain ⟨u,p,a,b⟩ := smaller dp (show 0<x-z by grind)
        exact ⟨u,p,a,by grind⟩
      · obtain ⟨u,p,a,b⟩ := smaller dp dp
        exact ⟨u,p,a,by grind⟩
      · obtain ⟨u,p,a,b⟩ := smaller dp (show 0<z-x by grind)
        exact ⟨u,p,a,by grind⟩
    refine ⟨u,up,?_⟩
    intro y hy lo hi
    rcases List.mem_cons.mp hy with q|q
    · subst y; exact e lo hi
    · exact k y q (by grind) (by grind)

def Strict (M : R → R) (x : R) :=
  ∃ δ : R, 0 < δ ∧ ∀ y : R, 0 ≤ y → x-δ < y → y < x+δ → y ≠ x → M x < M y

/-- The lower bound is attained, with no unlisted local minima and
all contacts strict. The positive knots need not be given in order. -/
theorem exact (hc : CompleteUnit R) (k : Nat) (z : Bool) (ne : 1 ≤ k+z.toNat) :
    let N := 2*k+z.toNat
    ∃ a : R, 0<a ∧ ∀ ks : List R, ks.length=k → ks.Nodup → (∀ x ∈ ks, 0<x) →
      ∃ (h : R) (ws : List R), Witness N a h ws ∧
        let M := objective N a h ws
        (∃ x, 0<x ∧ 1-h < M x) ∧
        (∀ x, Sharp.Minimizes M x ↔ x ∈ ks ∨ (z=true ∧ x=0)) ∧
        ∀ x, 0 ≤ x → 1-h ≤ M x ∧
          (Critical.LocalMin M x ↔ x ∈ ks ∨ (z=true ∧ x=0)) ∧
          (Critical.LocalMin M x → M x=1-h ∧ Strict M x) := by
  obtain ⟨a,ha,u⟩ := prescribed (R:=R) k z ne
  refine ⟨a,ha,?_⟩
  intro ks l nd' pos
  obtain ⟨h,ws,w,val,high,opt⟩ := u ks l pos
  have eq := w.local hc ks nd' pos z (by rw [l]) opt
  refine ⟨h,ws,w,high,opt,?_⟩
  intro x hx
  refine ⟨(val x hx).1,eq x hx,?_⟩
  intro m
  have vx := (val x hx).2.mpr ((eq x hx).mp m)
  obtain ⟨δ,dp,sep⟩ := isolated (Prescription.withZero z ks) x
  refine ⟨vx,δ,dp,?_⟩
  intro y hy lo hi dif
  have miss : y ∉ Prescription.withZero z ks :=
    fun mem => dif (sep y mem lo hi)
  have vy := val y hy
  have non := fun e => miss ((Prescription.knotsMem z ks y).mpr (vy.2.mp e))
  rw [vx]
  grind

#print axioms count
#print axioms exact
end PaidKnots
