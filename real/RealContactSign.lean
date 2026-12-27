import RealContactTaylor
import RealContactProduct

noncomputable section
namespace RealRestart.Contacts
open Optical.Taper Prism.JunctionLink Arbor Set Filter Topology
open scoped ContDiff
variable {K b c L₁ L₂ r t B x y z a d : ℝ} {f w v w₀ : ℝ→ℝ}
variable {j k n m:ℕ} {s:List ℝ}
set_option maxHeartbeats 1400000

theorem limitBounds (h:Power f x n) (k:j≤n)
    (l:Tendsto (fun r:ℝ=>(f r-f x)/(r-x)^j) (𝓝[>] x) (𝓝 z)) :
    (j<n → z=0) ∧ (j=n → 0<z):=by
  obtain ⟨P,Q,u,v,p,vw⟩:=h
  have t:Tendsto (fun r:ℝ=>r-x) (𝓝[>] x) (𝓝 (0:ℝ)):=by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (a:=x) (s:=Ioi x))).sub_const x)
  have a:=(t.pow (n-j)).mul (u.continuousAt (x:=x) |>.continuousWithinAt (s:=Ioi x) |>.tendsto)
  have b:=(t.pow (n-j)).mul (v.continuousAt (x:=x) |>.continuousWithinAt (s:=Ioi x) |>.tendsto)
  have e:∀ᶠ r in 𝓝[>] x,
      (r-x)^(n-j)*P r ≤ (f r-f x)/(r-x)^j ∧
      (f r-f x)/(r-x)^j ≤ (r-x)^(n-j)*Q r:=by
    filter_upwards [vw,self_mem_nhdsWithin] with r w i
    have g:=pow_pos (sub_pos.mpr (mem_Ioi.mp i)) j
    rw [le_div_iff₀ g,div_le_iff₀ g]
    have d:(r-x)^(n-j)*(r-x)^j=(r-x)^n:=by rw [←pow_add,Nat.sub_add_cancel k]
    rw [←d] at w
    constructor <;> linarith only [w.1,w.2]
  have lo:=le_of_tendsto_of_tendsto a l (e.mono fun _ j=>j.1)
  have hi:=le_of_tendsto_of_tendsto l b (e.mono fun _ j=>j.2)
  constructor
  · intro s
    rw [zero_pow (Nat.sub_pos_of_lt s).ne',zero_mul] at lo hi
    exact le_antisymm hi lo
  intro s
  rw [s,Nat.sub_self,pow_zero,one_mul] at lo
  exact p.trans_le lo

def Contact (f:ℝ→ℝ) (x:ℝ) (n:ℕ):=
  0<x ∧ (∀i:ℕ,0 < i → i<n → iteratedDeriv i f x=0) ∧ 0 < iteratedDeriv n f x

theorem order (u:Regular f) (h:Power f x n) (px:0<x) (pn:0<n):Contact f x n:=by
  have start (j:ℕ) (r:j<n) : ∀i:ℕ,0 < i → i≤j → iteratedDeriv i f x=0:=by
    induction j with
    | zero => intro i l v;omega
    | succ j ih =>
      have q:=ih (by omega)
      intro i l v
      rcases lt_or_eq_of_le v with v|rfl
      · exact q i l (by omega)
      have t:=(limitBounds h r.le (coefficient u px q)).1 r
      exact (mul_eq_zero.mp t).resolve_left (by positivity)
  refine ⟨px,fun i a b=>start i b i a le_rfl,?_⟩
  cases n with
  | zero => omega
  | succ n =>
    have r:=(limitBounds h le_rfl (coefficient u px (start n (by omega)))).2 rfl
    exact pos_of_mul_pos_right r (by positivity)
#print axioms order

end RealRestart.Contacts
