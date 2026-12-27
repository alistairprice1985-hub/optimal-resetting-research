import PhysicalTable
import SmoothOrderReal

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

open Prism.JunctionLink Arbor Set
variable {w v z : ℝ→ℝ} {b c d e : ℝ}

def LocalRates (f:ℝ→ℝ) (n:ℕ) := ∃s:List ℝ,s.length=n ∧ s.Nodup ∧
  ∀x∈s,0≤x ∧ IsLocalMinOn f (Ici 0) x

def GlobalRates (f:ℝ→ℝ) (n:ℕ) := ∃s:List ℝ,s.length=n ∧ s.Nodup ∧
  ∀x∈s,0≤x ∧ IsMinOn f (Ici 0) x

def CriticalRates (f:ℝ→ℝ) (n:ℕ) := ∃s, StationaryList f n s

theorem localOfGlobal {f:ℝ→ℝ} {n:ℕ} (h:GlobalRates f n) : LocalRates f n:=by
  obtain ⟨s,u,v,w⟩:=h
  exact ⟨s,u,v,fun x l=>⟨(w x l).1,(w x l).2.localize⟩⟩

theorem globalIff {f:ℝ→ℝ} : Global f x ↔ 0≤x ∧ IsMinOn f (Ici 0) x:=by
  rw [isMinOn_iff]
  rfl

theorem monotonePhi (kp:1≤K) (l:0≤d) (r:0≤e) (dl:d≤L₁) (el:e≤L₂) :
    Phi K d e ≤ Phi K L₁ L₂:=by
  have t : 0≤K:=by linarith
  have i : 0≤min K (min d e):=le_min t (le_min l r)
  have q:=Real.log_le_log (show 0<1+min K (min d e) by linarith)
    (add_le_add (le_refl (1:ℝ)) (min_le_min le_rfl (min_le_min dl el)))
  unfold Phi scaleLog
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt q) (by positivity))

theorem ceilingPhi (kp:1≤K) (_l:0≤d) (_r:0≤e) :
    ∃A:ℝ,Ceil complete K d e A ∧ A≤16*(Phi K d e)^4 ∧ 1≤Phi K d e:=by
  by_cases p:0<d ∧ 0<e
  · obtain ⟨u,k,s,h,_⟩:=sharpOrder kp p.1 p.2
    have z:=scorePhi kp s
    exact ⟨_,h,z.2.1,z.1⟩
  have s : d≤0 ∨ e≤0:=by
    by_cases v:0<d
    · exact Or.inr (le_of_not_gt fun w=>p ⟨v,w⟩)
    exact Or.inl (le_of_not_gt v)
  have t:0≤K:=by linarith
  have j:1≤Phi K d e:=by
    unfold Phi
    exact le_add_of_nonneg_right (by positivity)
  have a:1≤(Phi K d e)^4:=one_le_pow₀ j
  refine ⟨1,?_,by linarith,j⟩
  letI : Bridge.Euclidean ℝ:=Classical.choice (Bridge.metric complete)
  intro f g h b c m
  have ub : compactBudget K 0≤10^81*(1:ℝ):=by norm_num [compactBudget]
  exact ⟨fun n t x q=>((Prism.JunctionLink.short complete m s zero_le_one) n t x q).trans ub,
    fun w i v=> countsLength ((RealRestart.canonical m).small _ s zero_le_one).wells i v le_rfl ub⟩

theorem countAt (g:Medium w v z b c d e K) (dl:d≤L₁) (el:e≤L₂) {n:ℕ}
    (h:LocalRates (physicalMean g complete) n ∨ CriticalRates (physicalMean g complete) n) :
    (n:ℝ)≤10^21*Phi K L₁ L₂:=by
  obtain ⟨_,_,_,l,r⟩:=g.lengths
  obtain ⟨A,i,v,p⟩:=ceilingPhi g.bound l r
  obtain ⟨a,q⟩:=i w _ _ _ _ g
  have bound : (n:ℝ)^4≤10^81*A:=by
    rcases h with ⟨s,rfl,nd,st⟩ | ⟨s,st⟩
    · exact q s nd (fun x l=>toWell (st x l).1 (st x l).2)
    exact a _ _ _ (fromList g st)
  apply le_trans _ (mul_le_mul_of_nonneg_left (monotonePhi g.bound l r dl el) (by positivity))
  apply unquartic (by positivity)
  rw [mul_pow]
  linarith [show 0≤(Phi K d e)^4 by positivity]
#print axioms countAt
end RealRestart
