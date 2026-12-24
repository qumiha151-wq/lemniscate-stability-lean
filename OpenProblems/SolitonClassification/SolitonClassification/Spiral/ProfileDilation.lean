import SolitonClassification.Spiral.EvenRotations

/-! # Similarity action on the closed Frenet data and rate normalization -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section

structure Scale where
  t : ℝ
  σ : ℝ
  pos : 0<t
  sign : σ^2=1

namespace Scale
variable (d : Scale) (p : Profile)

theorem nz : d.t≠0 := d.pos.ne'
theorem unit : d.σ≠0 := by
  intro h
  have q := d.sign
  norm_num [h] at q

theorem parameter (s : ℝ) :
    d.t*(s+p.c.period/d.t)=d.t*s+p.c.period := by rw [mul_add,mul_div_cancel₀ _ d.nz]

def curve : ClosedUnitFrenetCurve where
  period := p.c.period/d.t
  period_pos := div_pos p.c.period_pos d.pos
  x s := p.c.x (d.t*s)/d.t
  y s := d.σ*p.c.y (d.t*s)/d.t
  tx s := p.c.tx (d.t*s)
  ty s := d.σ*p.c.ty (d.t*s)
  k s := d.σ*d.t*p.c.k (d.t*s)
  v s := d.σ*d.t^2*p.c.v (d.t*s)
  w s := d.σ*d.t^3*p.c.w (d.t*s)
  dx s := by
    apply (((p.c.dx _).comp s (hasDerivAt_const_mul d.t)).div_const d.t).congr_deriv
    field_simp [d.nz]
  dy s := by
    apply ((((p.c.dy _).comp s (hasDerivAt_const_mul d.t)).const_mul d.σ).div_const d.t).congr_deriv
    field_simp [d.nz]
  dtx s := by
    apply ((p.c.dtx _).comp s (hasDerivAt_const_mul d.t)).congr_deriv
    linear_combination d.t*p.c.k (d.t*s)*p.c.ty (d.t*s)*d.sign
  dty s := by
    apply (((p.c.dty _).comp s (hasDerivAt_const_mul d.t)).const_mul d.σ).congr_deriv
    ring
  dk s := by
    apply (((p.c.dk _).comp s (hasDerivAt_const_mul d.t)).const_mul (d.σ*d.t)).congr_deriv
    ring
  dv s := by
    apply (((p.c.dv _).comp s (hasDerivAt_const_mul d.t)).const_mul (d.σ*d.t^2)).congr_deriv
    ring
  continuous_w := continuous_const.mul (p.c.continuous_w.comp (continuous_const.mul continuous_id))
  unit s := by
    rw [mul_pow,d.sign,one_mul]
    exact p.c.unit _
  periodic_x s := by simp only [d.parameter,p.c.periodic_x _]
  periodic_y s := by simp only [d.parameter,p.c.periodic_y _]
  periodic_tx s := by simp only [d.parameter,p.c.periodic_tx _]
  periodic_ty s := by simp only [d.parameter,p.c.periodic_ty _]
  periodic_k s := by simp only [d.parameter,p.c.periodic_k _]
  periodic_v s := by simp only [d.parameter,p.c.periodic_v _]

theorem force (s : ℝ) :
    (d.curve p).positionForce s = d.σ*d.t^3*p.c.positionForce (d.t*s) := by
  rw [ClosedUnitFrenetCurve.positionForce_eq,ClosedUnitFrenetCurve.positionForce_eq]
  simp only [ClosedUnitFrenetCurve.force,curve]
  linear_combination (d.σ*d.t^3*p.c.k (d.t*s)^3/2)*d.sign

theorem law (s : ℝ) : (d.curve p).positionForce s =
    -(d.t^4*p.a)*(d.curve p).normalSupport s -
      d.σ*d.t^4*p.b*(d.curve p).tangentSupport s := by
  rw [d.force,p.law]
  simp only [ClosedUnitFrenetCurve.normalSupport,ClosedUnitFrenetCurve.tangentSupport,curve]
  field_simp [d.nz]
  linear_combination d.σ*p.b*p.c.y (d.t*s)*p.c.ty (d.t*s)*d.sign

end Scale

end

/-! ## Transforming the peak, angular coefficient and turning integral -/

section
namespace Scale
variable (d : Scale) (p : Profile)

theorem stress (s : ℝ) : Radius.stress (d.curve p) s =
    d.t^2 * Radius.stress p.c (d.t*s) := by
  simp only [Radius.stress,curve]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity),mul_pow (d.t^2),Real.sq_sqrt (by positivity)]
  simp only [mul_pow,d.sign,one_mul]
  ring

def Valid := (d.t^4*p.a)^2 + (d.σ*d.t^4*p.b)^2=1 ∨ d.t^4*p.a=1

variable (r : d.Valid p)
def image : Profile where
  c := d.curve p
  a := d.t^4*p.a
  b := d.σ*d.t^4*p.b
  o := p.o/d.t
  law := d.law p
  normalized := r
  varies := by
    rintro ⟨k,h⟩
    apply p.varies
    refine ⟨k/(d.σ*d.t),fun s => ?_⟩
    have l : d.σ*d.t*p.c.k (d.t*(s/d.t))=k := h (s/d.t)
    rw [mul_div_cancel₀ _ d.nz,mul_comm] at l
    exact (eq_div_iff (mul_ne_zero d.unit d.nz)).mpr l
  peak s := by
    rw [d.stress,d.stress,mul_div_cancel₀ _ d.nz]
    exact mul_le_mul_of_nonneg_left (p.peak _) (sq_nonneg _)

theorem peak : (d.image p r).H=d.t^2*p.H := by
  change Radius.stress (d.curve p) (p.o/d.t) = _
  rw [d.stress,mul_div_cancel₀ _ d.nz]
  rfl

theorem amplitude : (d.image p r).A=d.t*p.A := by
  apply (sq_eq_sq₀ (d.image p r).Ap.le (mul_nonneg d.pos.le p.Ap.le)).mp
  rw [mul_pow,p.A_sq,Profile.A_sq,d.peak]

theorem length : (d.image p r).length = p.length/d.t^2 := by
  rw [Profile.length,d.amplitude]
  change p.c.period/d.t/(d.t*p.A)=p.c.period/p.A/d.t^2
  field_simp [d.nz,p.Ap.ne']

theorem rotation : (d.image p r).rotation = d.σ * p.rotation := by
  change (∫ s in (0:ℝ)..p.c.period/d.t, d.σ*d.t*p.c.k (d.t*s)) = _
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left _ d.nz,
    mul_zero,mul_div_cancel₀ _ d.nz,smul_eq_mul,Profile.rotation]
  field_simp [d.nz]

theorem pitch : (d.image p r).b/(d.image p r).a=d.σ*(p.b/p.a) := by
  change d.σ*d.t^4*p.b/(d.t^4*p.a)=_
  rw [mul_assoc,mul_div_assoc,mul_div_mul_left _ _ (pow_ne_zero 4 d.nz)]

end Scale

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.Scale.force
#print axioms ClosedSimilarity.Limits.Spiral.Scale.law
#print axioms ClosedSimilarity.Limits.Spiral.Scale.amplitude
#print axioms ClosedSimilarity.Limits.Spiral.Scale.length
#print axioms ClosedSimilarity.Limits.Spiral.Scale.rotation
#print axioms ClosedSimilarity.Limits.Spiral.Scale.pitch
