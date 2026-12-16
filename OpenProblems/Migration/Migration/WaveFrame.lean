import Migration.WaveComponents
import Migration.WaveEllipse

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace MigrationGeometry.Wave.Plane
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

/-- A real pair of coordinates determines a plane vector. -/
theorem projections {g u v : ℂ} (h : 0 < scal g g) (d : scal g u = scal g v)
    (e : area g u = area g v) : u = v := by
  apply Complex.ext
  · apply mul_left_cancel₀ h.ne'
    unfold scal area at *
    linear_combination g.re * d - g.im * e
  · apply mul_left_cancel₀ h.ne'
    unfold scal area at *
    linear_combination g.im * d + g.re * e

namespace Base
variable (p : Base) (x : ℝ)
def cosine := ((p.G x).re^2 - (p.G x).im^2) / p.M x
def sine := 2 * (p.G x).re * (p.G x).im / p.M x
def rate := 2 * p.δ / p.M x

theorem unit : p.cosine x ^ 2 + p.sine x ^ 2 = 1 := by
  have h := (p.positive x).ne'
  unfold cosine sine
  field_simp
  unfold M scal
  ring

theorem dc : HasDerivAt p.cosine (-p.rate x * p.sine x) x := by
  have h := (p.positive x).ne'
  have d := (((re (p.dg x)).pow 2).sub ((im (p.dg x)).pow 2)).div (p.first x) h
  convert d using 1 <;> try rfl
  simp only [rate,sine,← p.wr x,Complex.neg_re,Complex.neg_im]
  norm_num
  field_simp
  unfold M H scal area
  ring

theorem ds : HasDerivAt p.sine (p.rate x * p.cosine x) x := by
  have h := (p.positive x).ne'
  have d := (((re (p.dg x)).const_mul 2).mul (im (p.dg x))).div (p.first x) h
  convert d using 1 <;> try rfl
  simp only [Pi.mul_apply,rate,cosine,← p.wr x,Complex.neg_re,Complex.neg_im]
  field_simp
  unfold M H scal area
  ring

theorem exact (x : ℝ) :
    p.X x = Real.cos x • p.X 0 + Real.sin x • p.G 0 ∧
    p.G x = -Real.sin x • p.X 0 + Real.cos x • p.G 0 := by
  apply oscillator (θ := id) (r := fun _ => 1) rfl (fun z => hasDerivAt_id' z)
  · intro z
    simpa using p.dx z
  · intro z
    simpa using p.dg z

theorem periodic : Function.Periodic p.G (2 * Real.pi) := by
  intro z
  rw [(p.exact _).2,(p.exact z).2,Real.sin_add_two_pi,Real.cos_add_two_pi]

end Base

namespace Response
variable {p : Base} (f : Response p)

theorem closed_system (x : ℝ) :
    scal (p.G x) (f.V x) = deriv (deriv f.P) x ∧
    area (p.G x) (f.V x) =
      (2*p.δ*deriv f.P x - 4*p.δ^2*f.B x)/p.M x -
      deriv (fun z => p.M z * deriv f.B z) x := by
  refine ⟨(f.heat x).symm,?_⟩
  have l : (fun z => p.M z * deriv f.B z) = f.L := by
    ext z
    rw [(f.dB z).deriv,mul_div_cancel₀ _ (p.positive z).ne']
  rw [l,(f.dP x).deriv,eq_sub_iff_add_eq,eq_div_iff (p.positive x).ne']
  linarith only [f.conservation x]

theorem stationary_iff :
    (∀ x, f.V x = 0) ↔
    (∀ x, deriv (deriv f.P) x = 0) ∧
    (∀ x, p.M x * deriv (fun z => p.M z * deriv f.B z) x + 4*p.δ^2*f.B x =
      2*p.δ*deriv f.P x) := by
  constructor
  · intro h
    constructor
    · intro z
      simp [f.heat,h,scal]
    · intro z
      have e := (f.closed_system z).2
      simp only [h,area,Complex.zero_re,Complex.zero_im,mul_zero,sub_self] at e
      have a := (div_eq_iff (p.positive z).ne').mp (sub_eq_zero.mp e.symm)
      linarith
  · rintro ⟨a,b⟩ x
    apply projections (p.positive x)
    · rw [(f.closed_system x).1,a]
      simp [scal]
    · rw [(f.closed_system x).2,show area (p.G x) 0 = 0 by simp [area]]
      exact sub_eq_zero.mpr ((div_eq_iff (p.positive x).ne').mpr (by linarith [b x]))

end Response

end MigrationGeometry.Wave.Plane
#print axioms MigrationGeometry.Wave.Plane.Response.closed_system
#print axioms MigrationGeometry.Wave.Plane.Response.stationary_iff
#print axioms MigrationGeometry.Wave.Plane.Base.dc
#print axioms MigrationGeometry.Wave.Plane.Base.ds
