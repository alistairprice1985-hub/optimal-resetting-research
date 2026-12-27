import SwitchBMBand
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.BM
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y z a b c p q s t r h : R} {n k : Nat}
variable {f g u v : R → R}
variable {E : R → R}
variable {F G : R → R → R} {ws : List (R → R)}
open FirstStep
variable {μ ν : List (R × R)}

variable {d ε u₀ v₀ : R}
open Switch.Design
variable {j i : Row R} {L T H δ : R} {js ks : List (Row R)} {X Y : Nat → R}
variable {cs : List R}

def Earlier (i j : Row R) := i.key<j.key ∧ j.site<i.site ∧ i.hi≤j.lo ∧ 100000*i.amp≤j.amp

structure Plan (E : R → R) (b d ε T H : R) (js : List (Row R)) : Prop where
  le : T≤H
  ordered : js.Pairwise (fun j i => Earlier i j)
  sound : ∀ i∈js,Sound E b d i
  low : ∀ i∈js,T≤i.lo
  high : ∀ i∈js,i.hi≤H
  width : ∀ i∈js,1000000*ε≤i.amp
  cover : ∀ x,T<x → x<H → ∃ i∈js,i.lo≤x ∧ x≤i.hi

theorem Plan.add (v : Plan E b d ε T H js) (p : Sound E b d j) (l : j.lo=H)
    (w : 1000000*ε≤j.amp) (o : ∀ i∈js, Earlier i j) :
    Plan E b d ε T j.hi (j::js) := by
  have s := v.le; have y := p.lt
  refine ⟨by grind,List.pairwise_cons.mpr ⟨o,v.ordered⟩,?_,?_,?_,?_,?_⟩
  · intro i m; rcases List.mem_cons.mp m with rfl|m
    · exact p
    exact v.sound _ m
  · intro i m; rcases List.mem_cons.mp m with rfl|m
    · grind
    exact v.low _ m
  · intro i m; rcases List.mem_cons.mp m with rfl|m
    · exact le_refl _
    exact le_trans (v.high _ m) (by grind)
  · intro i m; rcases List.mem_cons.mp m with rfl|m
    · exact w
    exact v.width _ m
  intro x u t
  by_cases f : H≤x
  · exact ⟨j,by simp,by grind,by grind⟩
  obtain ⟨i,m,g,r⟩ := v.cover x u (by grind)
  exact ⟨i,by simp [m],g,r⟩

theorem amounts (js : List (Row R)) (h : ∀ i∈js,0<i.site) : ∃ r,0<r ∧ ∀ i∈js,r≤i.site := by
  induction js with
  | nil => exact ⟨1,by grind,by simp⟩
  | cons j js ih =>
    obtain ⟨s,p,u⟩ := ih (fun _ l => h _ (by simp [l]))
    obtain ⟨r,l,t,g⟩ := smaller p (h j (by simp))
    refine ⟨r,l,?_⟩
    intro i m; rcases List.mem_cons.mp m with rfl|m
    · exact le_of_lt g
    exact le_trans (le_of_lt t) (u _ m)

theorem plan (h : Profile E a b d u₀ v₀) (cs : List R) (c : ∀ x∈cs,0<x)
    (m : 0<s) (r : 4*s≤1) :
    ∃ δ,0<δ ∧ ∀ ε, 0<ε → ε≤δ → ∀ T,0<T → ∀ z,0<z →
      ∃ H js, Plan E b d ε T H js ∧ js.map Row.cost=cs ∧
        total js Row.err≤z ∧ ∀ i∈js,i.key<cs.length ∧ i.amp≤s := by
  induction cs generalizing s with
  | nil =>
    refine ⟨1,by grind,?_⟩
    intro ε _ _ T _ z p
    exact ⟨T,[],⟨le_refl _,by simp,by simp,by simp,by simp,by simp,by intros; grind⟩,
      rfl,le_of_lt p,by simp⟩
  | cons x cs ih =>
    obtain ⟨t,tp,_,e⟩ := tiny m (show (0:R)<100000 by grind)
    obtain ⟨u,p,y⟩ := ih (fun _ i => c _ (by simp [i])) tp (by grind)
    obtain ⟨δ,dp,g,_⟩ := smaller p (zero_lt_one (R:=R))
    obtain ⟨v,vp,_,q⟩ := tiny m (show (0:R)<1000000 by grind)
    obtain ⟨w,wp,hl,hw⟩ := smaller dp vp
    refine ⟨w,wp,?_⟩
    intro ε ep hε T l z zp
    obtain ⟨f,fp,fz⟩ := between zp
    obtain ⟨H,js,n,k,err,low⟩ := y ε ep (by grind) T l f fp
    obtain ⟨a',ap,j⟩ := amounts js (fun i v => (n.sound _ v).near)
    obtain ⟨i,o,u0,c0,d0,q0,t0,b0⟩ := put h (show 0<z-f by grind)
      (lt_of_lt_of_le l n.le) ap cs.length (c x (by simp)) m r
    refine ⟨i.hi,i::js,n.add o t0 (by grind) ?_,by simp [k,c0],?_,?_⟩
    · intro v m0
      have := low v m0
      have := j v m0
      have := n.high v m0
      unfold Earlier; grind
    · change i.err+total js Row.err≤z; grind
    intro v n0
    rcases List.mem_cons.mp n0 with eq|m0
    · rw [eq,u0,d0,List.length_cons]; grind
    have := low v m0
    rw [List.length_cons]; grind

theorem layout (h : Profile E a b d u₀ v₀) (cs : List R) (c : ∀ x∈cs,0<x) :
    ∃ ε L T H js,0<ε ∧ 1000000*ε≤1 ∧ Home E a ε L T ∧
      Plan E b d ε T H js ∧ js.map Row.cost=cs ∧ total js Row.err≤ε := by
  obtain ⟨s,p,_,q⟩ := tiny (zero_lt_one (R:=R)) (show (0:R)<4 by grind)
  obtain ⟨δ,dp,g⟩ := plan h cs c p (le_of_lt q)
  obtain ⟨w,wp,_,v⟩ := tiny (zero_lt_one (R:=R)) (show (0:R)<1000000 by grind)
  obtain ⟨ε,ep,k,t⟩ := smaller dp wp
  obtain ⟨L,T,u⟩ := home h ep
  obtain ⟨H,js,n,b0,e,_⟩ := g ε ep (le_of_lt k) T (lt_trans u.low u.lt) ε ep
  exact ⟨ε,L,T,H,js,ep,by grind,u,n,b0,e⟩

#print axioms layout
end Switch.BM
