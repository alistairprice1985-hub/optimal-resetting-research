import LaunchDesign
import ContactOrder
import RealContactSign

noncomputable section
namespace RealRestart.Launch
open Transition MeasureTheory ProbabilityTheory Stopped Prism.JunctionLink Arbor Set
variable {b c d e r t K L₁ L₂ x y q ε : ℝ} {n k : ℕ}
variable {w v z f h : ℝ→ℝ}
variable {g:Medium w v z b c d e K}
set_option maxHeartbeats 1600000

open Optical.Taper Junction Filter Topology
variable {B:ℝ} {s:List ℝ}

theorem transferOrder (e:EqOn f h (Ici 0)) (a:Contacts.Contact f r n):
    Contacts.Contact h r n:=by
  have u:f =ᶠ[𝓝 r] h:=eventuallyEq_of_mem (Ici_mem_nhds a.1) e
  refine ⟨a.1,fun i p q=>?_,?_⟩
  · rw [←u.iteratedDeriv_eq]
    exact a.2.1 _ p q
  rw [←u.iteratedDeriv_eq]
  exact a.2.2

/-- A repeated entry controls the exact order of vanishing. -/
def AtOrder (P:(ℝ→ℝ)→Prop) (K L₁ L₂ b B t x y:ℝ) (s:List ℝ):=
  ∃w v:ℝ→ℝ,P w ∧ P v ∧
    ∃ (g:Medium flat w v b (1-b) L₁ L₂ K), ∃π Y, Runs g π Y ∧
    (∀r:ℝ,0≤r → B≤b*reported g π Y r ∧ (B=b*reported g π Y r ↔ r∈s)) ∧
    (∀r∈s,Contacts.Contact (reported g π Y) r (2*s.count r)) ∧
    Depth.Control b B t x y s (reported g π Y) ∧ Depth.Cap b B t x y s (reported g π Y)

theorem realizeOrder {P:(ℝ→ℝ)→Prop} (mode:Boundary.Design ℝ) (p:∀w,mode.accepts w → P w)
    (bp:0<b) (bv:0<B) (tp:0<t) (px:0<x) (ins:∀r∈s,x<r ∧ r<y)
    (a:Boundary.ExactContact mode complete b (1-b) L₁ L₂ K B t x y s):
    AtOrder P K L₁ L₂ b B t x y s:=by
  obtain ⟨w,v,wi,vi,g,_,e,l,h⟩:=a
  obtain ⟨π,Y,o⟩:=existsRuns g
  refine ⟨w,v,p _ wi,p _ vi,g,π,Y,o,?_,?_,?_,?_⟩
  · intro r i
    rw [o.eq i]
    exact e _ i
  · intro r i
    have r₀:=px.trans (ins r i).1
    have s₀ : 0<s.count r:=List.count_pos_iff.mpr i
    have b:=Contacts.sandwich bp bv tp i (ins r i) ((e r r₀.le).2.mpr i) l h
    exact transferOrder o.eq.symm (Contacts.order (Contacts.regularMean g) b r₀ (by omega))
  · intro r i j
    rw [o.eq (px.trans i).le]
    exact l r i j
  intro r i j
  rw [o.eq (px.trans i).le]
  exact h r i j

/-- One open interval and one level work for every multiset of
the stated cardinality, including collisions of arbitrary order. -/
theorem prescribeOrder (kp:1≤K) (l:0<L₁) (r:0<L₂) (big:10^41≤Phi K L₁ L₂) :
    ∃M:ℕ,1≤M ∧ Phi K L₁ L₂≤10^23*(M:ℝ) ∧
    ∀m:ℕ,1≤m → m≤M →
    ∃x y B t:ℝ,0<x ∧ x<y ∧ 0<B ∧ 0<t ∧
      2*t≤((2*m:ℕ):ℝ)*(y-x) ∧ 10^44*t*((2*m:ℕ):ℝ)^2=1 ∧
    ∀s:List ℝ,s.length=m → (∀r∈s,x<r ∧ r<y) →
    let b:=min 1 (min L₁ L₂)/2
    AtOrder UnitNearVertex K L₁ L₂ b B t x y s ∧
    ∀N:ℕ,AtOrder (JetNearVertex N) K L₁ L₂ b B t x y s:=by
  obtain ⟨u,k,i,_,_⟩:=polynomialOrder kp l r
  have a:=(scorePhi kp i).2.2
  have b:=pow_le_pow_left₀ (by positivity) big 4
  obtain ⟨M,v,z,h⟩:=Boundary.allContacts complete kp i (by linarith)
  refine ⟨M,v,?_,?_⟩
  · apply unquartic (by positivity)
    rw [mul_pow]
    linarith [show (0:ℝ)≤(M:ℝ)^4 by positivity]
  rw [←junctionOfIndex i]
  intro m pm l
  obtain ⟨x,y,B,t,px,xy,pB,pt,q,j,u₀⟩:=h m pm l
  refine ⟨x,y,B,t,px,xy,pB,pt,q,j,?_⟩
  intro s v ins
  constructor
  · exact realizeOrder smoothForm (fun _=>nearVertex) (half_pos i.pos) pB pt px ins (u₀ s v ins _)
  intro N
  exact realizeOrder (Boundary.jets ℝ (N+1)) (fun _ z=>(jetAtVertex z).1)
    (half_pos i.pos) pB pt px ins (u₀ s v ins _)

#print axioms prescribeOrder

end RealRestart.Launch
