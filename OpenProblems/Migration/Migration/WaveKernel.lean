import Migration.WaveVectors
import Migration.WaveModes

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace MigrationGeometry.Wave.Plane
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Base
variable (p : Base)

def neutral (t r s : ℝ) :=
  p.vector (fun _ => t) (fun z => r*p.cosine z + s*p.sine z)

theorem neutral_periodic (t r s : ℝ) : Function.Periodic (p.neutral t r s) (2*Real.pi) := by
  intro z
  simp only [neutral,vector,cosine,sine,M,p.periodic z]

theorem neutral_injective {t r s t' r' s' : ℝ}
    (e : p.neutral t r s = p.neutral t' r' s') : t = t' ∧ r = r' ∧ s = s' := by
  have v (x : ℝ) := congrFun e x
  have h := congrArg (scal (p.G 0)) (v 0)
  simp only [neutral,vector_scal] at h
  have u (z : ℝ) : r*p.cosine z + s*p.sine z = r'*p.cosine z + s'*p.sine z := by
    have k := congrArg (area (p.G z)) (v z)
    simp only [neutral,vector_area] at k
    exact mul_left_cancel₀ (p.positive z).ne' k
  have l := p.modes r s 0
  rw [funext u] at l
  have pos : 0 < p.rate 0 := div_pos (mul_pos (by norm_num) p.pos) (p.positive 0)
  have w := mul_left_cancel₀ pos.ne' (l.unique (p.modes r' s' 0))
  refine ⟨h,?_,?_⟩
  · linear_combination p.cosine 0 * u 0 - p.sine 0 * w - (r-r') * p.unit 0
  · linear_combination p.sine 0 * u 0 + p.cosine 0 * w - (s-s') * p.unit 0

end Base

namespace Response
variable {p : Base} (f : Response p)

theorem zero_of_neutral {t r s : ℝ} (e : f.U = p.neutral t r s) : ∀ x, f.V x = 0 := by
  have a : f.P = fun _ => t := by
    ext x
    unfold P
    rw [e,Base.neutral,p.vector_scal]
  have b : f.B = fun z => r*p.cosine z + s*p.sine z := by
    ext x
    unfold B F
    rw [e,Base.neutral,p.vector_area,mul_div_cancel_left₀ _ (p.positive x).ne']
  have v : (fun z => p.M z * deriv f.B z) =
      fun z => 2*p.δ * (s*p.cosine z - r*p.sine z) := by
    ext z
    rw [b,(p.modes r s z).deriv,← mul_assoc,Base.rate,mul_div_cancel₀ _ (p.positive z).ne']
  apply f.stationary_iff.mpr
  constructor
  · simp [a]
  · intro z
    have h := (p.positive z).ne'
    rw [v,((p.modes2 r s z).const_mul (2*p.δ)).deriv,b,a,deriv_const,Base.rate]
    field_simp
    ring

theorem neutral_of_zero (per : Function.Periodic f.U (2*Real.pi)) (hv : ∀ x, f.V x = 0) :
    ∃ t r s : ℝ, f.U = p.neutral t r s := by
  obtain ⟨r,s,h⟩ := f.fundamental per hv
  refine ⟨f.P 0,r,s,?_⟩
  ext1 z
  apply projections (p.positive z)
  · rw [Base.neutral,p.vector_scal]
    exact (f.first_zero per hv).2 z
  · rw [Base.neutral,p.vector_area,← h z]
    exact (mul_div_cancel₀ _ (p.positive z).ne').symm

end Response

/-- The complete periodic kernel, given by three independent coefficients. -/
theorem all_neutral (p : Base) (u : ℝ → ℂ) :
    (Function.Periodic u (2*Real.pi) ∧ ∃ f : Response p, f.U = u ∧ ∀ z, f.V z = 0) ↔
      ∃ t r s : ℝ, u = p.neutral t r s := by
  constructor
  · rintro ⟨per,f,rfl,zero⟩
    exact f.neutral_of_zero per zero
  · rintro ⟨t,r,s,rfl⟩
    have sm : ContDiff ℝ ∞ (p.neutral t r s) := p.smooth_vector contDiff_const
      ((contDiff_const.mul p.smoothC).add (contDiff_const.mul p.smoothS))
    obtain ⟨f,h⟩ := p.respond sm
    exact ⟨p.neutral_periodic t r s,f,h,f.zero_of_neutral h⟩

end MigrationGeometry.Wave.Plane
#print axioms MigrationGeometry.Wave.Plane.Base.neutral_injective
#print axioms MigrationGeometry.Wave.Plane.all_neutral
