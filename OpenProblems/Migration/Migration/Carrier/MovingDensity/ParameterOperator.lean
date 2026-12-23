import Migration.Carrier.MovingDensity.ThicknessComparison
import Migration.Carrier.MovingDensity.FixedDomain

/-! # An affine operator in four coefficients on the common domain -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MovingDensity

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}
variable {w a b m : ℂ} {s : State} {f : Data}
abbrev Readout := State →L[ℂ] BC

def Sine : BC := BoundedContinuousFunction.ofNormedAddCommGroup si
  (by unfold si; fun_prop) 1 sin_norm
def Cosine : BC := BoundedContinuousFunction.ofNormedAddCommGroup co
  (by unfold co; fun_prop) 1 cos_norm

def read (i : Slot) : Readout := (ContinuousLinearMap.proj i).comp space.subtypeL

def times (v : BC) (e : Readout) : Readout := (ContinuousLinearMap.mul ℂ BC v).comp e

def beta : Readout := read .bq + (2:ℂ) • times Cosine (read .r)
def M (b : ℂ) := Sine*Sine + b • (Cosine*Cosine)

/-- The four coefficients stand for d, d², ω and 1/ω. -/
def rows (a b w m : ℂ) : State →L[ℂ] Inputs :=
  ContinuousLinearMap.pi fun i => match i with
    | .G => read .zq + (w+1) • read .y - (2*a) • read .r
    | .J => times (M b) beta - read .current
    | .P => m • read .source - (times (M b) (read .b) + (2*a) • times Cosine (read .z))

theorem rowG (a b w m : ℂ) (s : State) (x : ℝ) :
    rows a b w m s .G x = s.val .zq x + (w+1)*s.val .y x - 2*a*s.val .r x := rfl
theorem rowJ (a b w m : ℂ) (s : State) (x : ℝ) :
    rows a b w m s .J x = (si x*si x+b*(co x*co x)) *
      (s.val .bq x + 2*(co x*s.val .r x)) - s.val .current x := rfl
theorem rowP (a b w m : ℂ) (s : State) (x : ℝ) :
    rows a b w m s .P x = m*s.val .source x -
      ((si x*si x+b*(co x*co x))*s.val .b x + 2*a*(co x*s.val .z x)) := rfl

theorem rows_symm (a b w m : ℂ) (s : State) : rows a b w m s ∈ dataSpace := by
  have p (i : Slot) := (symmetry_state s i).per
  have j (i : Slot) := (symmetry_state s i).flip
  intro i
  constructor
  · intro q
    cases i <;> simp only [rowG,rowJ,rowP,p _ q,si,co,sin_add_two_pi,cos_add_two_pi]
  · intro q
    cases i <;> simp only [rowG,rowJ,rowP,j _ q,Slot.sign,Row.sign,si,co,sin_pi_sub,
      cos_pi_sub,Complex.ofReal_neg] <;> ring

abbrev Operator := State →L[ℂ] Data

def pencil (a b w m : ℂ) : Operator :=
  (rows a b w m).codRestrict dataSpace (rows_symm a b w m)

def system (d w : ℂ) : Operator := pencil d (d^2) w w⁻¹
def inverse (d w : ℂ) := (system d w).inverse

end

/-! ## A polynomial dependence on thickness and joint holomorphic dependence off the zero frequency -/

section
open MigrationGeometry.Density
variable {u v : Phase} {μ N d x q K L : ℝ}
variable {w a b m : ℂ} {s : State} {f : Data}

def baseOp : Operator := pencil 0 0 0 0
def firstOp : Operator := pencil 1 0 0 0 - baseOp
def secondOp : Operator := pencil 0 1 0 0 - baseOp
def freqOp : Operator := pencil 0 0 1 0 - baseOp
def reciprocalOp : Operator := pencil 0 0 0 1 - baseOp

theorem pencil_affine (a b w m : ℂ) :
    pencil a b w m = baseOp + a • firstOp + b • secondOp + w • freqOp + m • reciprocalOp := by
  apply ContinuousLinearMap.ext
  intro s
  apply Subtype.ext
  funext i
  apply BoundedContinuousFunction.ext
  intro q
  change rows a b w m s i q = rows 0 0 0 0 s i q +
    a*(rows 1 0 0 0 s i q - rows 0 0 0 0 s i q) +
    b*(rows 0 1 0 0 s i q - rows 0 0 0 0 s i q) +
    w*(rows 0 0 1 0 s i q - rows 0 0 0 0 s i q) +
    m*(rows 0 0 0 1 s i q - rows 0 0 0 0 s i q)
  cases i <;> simp only [rowG,rowJ,rowP] <;> ring

theorem scalar_map {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ × ℂ → ℂ} {x : ℂ × ℂ} (u : ContDiffAt ℂ ∞ f x) (e : E) :
    ContDiffAt ℂ ∞ (fun z => f z • e) x :=
  (ContinuousLinearMap.toSpanSingleton ℂ e).contDiff.contDiffAt.comp x u

theorem system_smooth (d : ℂ) (n : w≠0) :
    ContDiffAt ℂ ∞ (Function.uncurry system) (d,w) := by
  unfold Function.uncurry system
  simp only [pencil_affine]
  exact (((contDiffAt_const.add (scalar_map contDiffAt_fst firstOp)).add
    (scalar_map (contDiffAt_fst.pow 2) secondOp)).add
    (scalar_map contDiffAt_snd freqOp)).add
    (scalar_map (contDiffAt_snd.inv n) reciprocalOp)

theorem inverse_smooth {d : ℂ} (n : w≠0) (p : (system d w).IsInvertible) :
    ContDiffAt ℂ ∞ (Function.uncurry inverse) (d,w) :=
  p.contDiffAt_map_inverse.comp (f:=Function.uncurry system) (d,w) (system_smooth d n)

end

end MovingDensity

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingDensity.rowG
#print axioms MigrationGeometry.Carrier.MovingDensity.rowJ
#print axioms MigrationGeometry.Carrier.MovingDensity.rowP
#print axioms MigrationGeometry.Carrier.MovingDensity.rows_symm
#print axioms MigrationGeometry.Carrier.MovingDensity.pencil_affine
#print axioms MigrationGeometry.Carrier.MovingDensity.inverse_smooth
