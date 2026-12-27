import SwitchBMLaw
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


def gap (f : R → R) (a b : R) (x : R) := (a+b*x*x)*f x-x*x
noncomputable def mid (f : R → R) (b : R) (x : R) := 2*b*f x*f x-2*f x+x*der f x
def sq (f : R → R) (x : R) := 2*f x*f x
noncomputable def peak (f : R → R) (x : R) := x*x*x*der f x

theorem Nice.gapN (h : Nice f) (a b : R) : Nice (gap f a b) :=
  (((Nice.const a).add (((Nice.const b).mul .id).mul .id)).mul h).sub (.mul .id .id)
theorem Nice.midN (h : Nice f) (b : R) : Nice (mid f b) :=
  ((((Nice.const (2*b)).mul h).mul h).sub ((Nice.const 2).mul h)).add (.mul .id h.d)
theorem Nice.sqN (h : Nice f) : Nice (sq f) := ((Nice.const 2).mul h).mul h

theorem Nice.first (h : Nice f) (a b x : R) :
    wr f (gap f a b) x=x*mid f b x := by
  unfold wr gap mid
  have d := ((Nice.const b).mul .id).mul .id
  rw [(((Nice.const a).add d).mul h).dSub (.mul .id .id), ((Nice.const a).add d).dMul h,
    (Nice.const a).dAdd d, ((Nice.const b).mul .id).dMul .id, (Nice.const b).dMul .id,
    Nice.id.dMul .id, derEq (Diff.const a),derEq (Diff.const b),derEq Diff.id]
  grind

theorem Nice.second (h : Nice f) (b x : R) :
    wr (sq f) (peak f) x=x*x*wr (sq f) (mid f b) x := by
  have d := (Nice.const (2*b)).mul h
  have v := (Nice.const 2).mul h
  unfold wr sq peak mid
  rw [((Nice.id.mul .id).mul .id).dMul h.d, (Nice.id.mul .id).dMul .id,
    Nice.id.dMul .id,v.dMul h, ((d.mul h).sub v).dAdd (.mul .id h.d),
    (d.mul h).dSub v,d.dMul h, h.dScale (2*b), h.dScale 2,
    Nice.id.dMul h.d,derEq Diff.id]
  grind

theorem transformNice (e : Exponential E) (m : Valid μ) : Nice (transformF E μ) :=
  mixNice (F:=heat E) m (fun _ _ => (Pair.heat e).sec _)

def miss (E : R → R) (μ : List (R×R)) (x : R) := 1-transformF E μ x

theorem missNice (e : Exponential E) (m : Valid μ) : Nice (miss E μ) :=
  (Nice.const 1).sub (transformNice e m)

theorem peakMiss (e : Exponential E) (m : Valid μ) : peak (miss E μ)=topF E μ := by
  have h : ∀ s, topF E μ s= -(s*s*s*der (transformF E μ) s) := by
    induction μ with
    | nil =>
      intro s
      change (0:R)= -(s*s*s*der (fun _ => 0) s)
      rw [derEq (Diff.const _)]; grind
    | cons i μ ih =>
      intro s
      have z : der (heat E i.1)=(fun s => -i.1*heat E i.1 s) := derEq (e.linear _)
      change i.2*(i.1*(s*s*s*heat E i.1 s))+topF E μ s=
        -(s*s*s*der (fun s => i.2*heat E i.1 s+transformF E μ s) s)
      have d := (Pair.heat e).sec i.1
      rw [((Nice.const i.2).mul d).dAdd (transformNice e m.tail),d.dScale _,z,ih m.tail s]; grind
  funext s
  unfold peak miss
  rw [(Nice.const 1).dSub (transformNice e m),derEq (Diff.const _),h]; grind

#print axioms Nice.second
end Switch.BM
