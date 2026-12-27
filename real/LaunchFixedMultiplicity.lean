import LaunchMultiplicity
import RealContactFixed

noncomputable section
namespace RealRestart.Launch
open Transition MeasureTheory ProbabilityTheory Stopped Prism.JunctionLink Arbor Set
variable {b c d e r t K L₁ L₂ x y q ε : ℝ} {n k : ℕ}
variable {w v z f h : ℝ→ℝ}
variable {g:Medium w v z b c d e K}
set_option maxHeartbeats 1600000

open Optical.Taper Junction Filter Topology
variable {B Z:ℝ} {s:List ℝ}
/-- A repeated entry controls the exact order of vanishing. -/
def AtFixedOrder (P:(ℝ→ℝ)→Prop) (K L₁ L₂ b c Z B t x y:ℝ) (s:List ℝ):=
  ∃w v:ℝ→ℝ,P w ∧ P v ∧
    ∃ (g:Medium flat w v b c L₁ L₂ K), ∃π Y, Runs g π Y ∧
    (∀r:ℝ,0≤r → B≤Z*reported g π Y r ∧ (B=Z*reported g π Y r ↔ r∈s)) ∧
    (∀r∈s,Contacts.Contact (reported g π Y) r (2*s.count r)) ∧
    Depth.Control Z B t x y s (reported g π Y) ∧ Depth.Cap Z B t x y s (reported g π Y)

theorem realizeFixedOrder {P:(ℝ→ℝ)→Prop} (mode:Boundary.Design ℝ) (p:∀w,mode.accepts w → P w)
    (zp:0<Z) (bv:0<B) (tp:0<t) (px:0<x) (ins:∀r∈s,x<r ∧ r<y)
    (a:Fixed.Assigned mode complete b c L₁ L₂ K Z B t x y s):
    AtFixedOrder P K L₁ L₂ b c Z B t x y s:=by
  obtain ⟨w,v,wi,vi,g,_,e,l,h⟩:=a
  obtain ⟨π,Y,o⟩:=existsRuns g
  refine ⟨w,v,p _ wi,p _ vi,g,π,Y,o,?_,?_,?_,?_⟩
  · intro r i
    rw [o.eq i]
    exact e _ i
  · intro r i
    have r₀:=px.trans (ins r i).1
    have s₀ : 0<s.count r:=List.count_pos_iff.mpr i
    have b:=Contacts.sandwich zp bv tp i (ins r i) ((e r r₀.le).2.mpr i) l h
    exact transferOrder o.eq.symm (Contacts.order (Contacts.regularMean g) b r₀ (by omega))
  · intro r i j
    rw [o.eq (px.trans i).le]
    exact l r i j
  intro r i j
  rw [o.eq (px.trans i).le]
  exact h r i j


/-- At a specified interior junction, every multiset of the constructed
size in one common interval is realized at one common level. -/
theorem prescribeFixedOrder (kp:1≤K) (bp:0<b) (cp:0<c) (unit:b+c=1)
    (l:0<L₁) (r:0<L₂) (big:10^54<(b*c)^3*psi K L₁ L₂) :
    ∃m:ℕ,1≤m ∧ (b*c)^3*psi K L₁ L₂≤10^54*(m:ℝ) ∧
    ∃x y Z B t:ℝ,0<x ∧ x<y ∧ 0<Z ∧ 0<B ∧ 0<t ∧
      2≤10^44*((2*m:ℕ):ℝ)^3*(y-x) ∧
    ∀s:List ℝ,s.length=m → (∀r∈s,x<r ∧ r<y) →
    AtFixedOrder UnitNearVertex K L₁ L₂ b c Z B t x y s ∧
    ∀N:ℕ,AtFixedOrder (JetNearVertex N) K L₁ L₂ b c Z B t x y s:=by
  obtain ⟨m,p,z,x,y,Z,B,t,px,xy,pz,pB,pt,q,a⟩:=Contacts.fixedOrdered kp bp cp unit l r big
  refine ⟨m,p,z,x,y,Z,B,t,px,xy,pz,pB,pt,q,?_⟩
  intro s v ins
  constructor
  · exact realizeFixedOrder smoothForm (fun _=>nearVertex) pz pB pt px ins (a s v ins _)
  intro N
  exact realizeFixedOrder (Boundary.jets ℝ (N+1)) (fun _ z=>(jetAtVertex z).1)
    pz pB pt px ins (a s v ins _)
#print axioms prescribeFixedOrder

end RealRestart.Launch
