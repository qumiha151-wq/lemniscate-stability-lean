import SolitonClassification.NearMinimum.TerminalSigns

/-! # Cube-root oscillator clock and a lower bound on its forcing integral -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open PhaseOrder
namespace Cubic
variable {t s k a b H C σ : ℝ} {P : ℝ → ℝ}

/-- In the repository's oscillator convention the dimensional phase is
√2 times the phase measured from the crest. -/
def raw (t : ℝ) := t^3/√2+crest
def shape (σ t : ℝ) := σ*√2*M (raw t)
def slope (σ t : ℝ) := σ*V (raw t)
def u (σ t : ℝ) := shape σ t^2/2

theorem raw_d (t : ℝ) : HasDerivAt raw (3*t^2/√2) t := by
  apply ((((hasDerivAt_id' t).pow 3).div_const (√2)).add_const crest).congr_deriv
  ring

theorem shape_d (σ t : ℝ) : HasDerivAt (shape σ) (3*t^2*slope σ t) t := by
  apply (((M_d _).comp t (raw_d t)).const_mul (σ*√2)).congr_deriv
  unfold slope
  field_simp

theorem slope_d (e : σ^2=1) (t : ℝ) : HasDerivAt (slope σ) (3*t^2*(-shape σ t^3/2)) t := by
  apply (((V_d _).comp t (raw_d t)).const_mul σ).congr_deriv
  rw [shape,mul_pow,mul_pow,show σ^3=σ by rw [pow_succ,e,one_mul],
    show (√2:ℝ)^3=2*√2 by rw [pow_succ,Real.sq_sqrt (by norm_num)]]
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

theorem energy (e : σ^2=1) (t : ℝ) : u σ t^2+slope σ t^2=1 := by
  rw [u,shape,slope,mul_pow,mul_pow,mul_pow,e,Real.sq_sqrt (by norm_num)]
  linear_combination oval (raw t)

theorem bounds (e : σ^2=1) (t : ℝ) :
    0≤u σ t ∧ u σ t≤1 ∧ |shape σ t|≤2 ∧ |slope σ t|≤1 := by
  have i := energy e t
  have y : 0≤u σ t := by unfold u;positivity
  have x : u σ t≤1 := by nlinarith only [i,y,sq_nonneg (slope σ t)]
  refine ⟨y,x,?_,?_⟩
  · unfold u at x
    exact le_of_sq_le_sq (by rw [sq_abs];linarith only [x]) (by norm_num)
  exact le_of_sq_le_sq (by rw [sq_abs];linarith only [i,sq_nonneg (u σ t)]) zero_le_one

/-- One elementary product replaces a mean-value computation for the
positive part of the comparison. -/
def area (σ t : ℝ) := t^3-shape σ t*slope σ t

theorem area_d (e : σ^2=1) (t : ℝ) :
    HasDerivAt (area σ) (9*t^2*u σ t^2) t := by
  apply (((hasDerivAt_id' t).pow 3).sub ((shape_d σ t).mul (slope_d e t))).congr_deriv
  have h := energy e t
  unfold u at h ⊢
  linear_combination -3*t^2*h

theorem area_error (e : σ^2=1) (t : ℝ) : |area σ t-t^3|≤2 := by
  rw [area,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul]
  obtain ⟨_,_,h,k⟩ := bounds e t
  exact (mul_le_of_le_one_right (abs_nonneg _) k).trans h

end Cubic

end

/-! ## Strict terminal signal without averaging a differentiated oscillator -/

section
open PhaseOrder
namespace Cubic
variable {t s k a b H C σ : ℝ} {P : ℝ → ℝ}

/-- A fixed fraction of the oscillator projection gives a uniform
terminal response without a separate averaging theorem. -/
theorem pulse (e : σ^2=1) (i : 0<C) (j : 0<k) (l : k*b=H)
    (m : k^3*(a^3+4)≤H^3/2)
    (v : ∀ t∈Icc a b, C*(3*k^3*t^2*u σ t)≤P t) :
    Pulse P a b (C*H^3/6) := by
  refine ⟨fun t => C*k^3/3*area σ t,?_,?_⟩
  · have n := (abs_le.mp (area_error e a)).2
    have q := (abs_le.mp (area_error e b)).1
    have h : k^3*b^3=H^3 := by rw [←mul_pow,l]
    have p : H^3/2≤k^3*(area σ b-area σ a) := by
      have w : b^3-(a^3+4)≤area σ b-area σ a := by linarith only [n,q]
      linarith only [mul_le_mul_of_nonneg_left w (pow_pos j 3).le,m,h]
    linarith only [mul_le_mul_of_nonneg_left p i.le]
  intro t r
  obtain ⟨x,y,_⟩ := bounds e t
  refine ⟨_,(area_d e t).const_mul (C*k^3/3),le_trans ?_ (v t r)⟩
  have s : u σ t^2≤u σ t := by nlinarith only [x,y]
  linarith only [mul_le_mul_of_nonneg_left s (by positivity : 0≤C*k^3*t^2)]

theorem ready {k : ℕ → ℝ} (p : Tendsto k atTop (𝓝 0)) (h : 0<H) (a : ℝ) :
    ∀ᶠ n in atTop, k n^3*(a^3+4)≤H^3/2 := by
  have d := (p.pow 3).mul_const (a^3+4)
  rw [zero_pow (by decide : 3≠0),zero_mul] at d
  exact (d.eventually_lt_const (by positivity : 0<H^3/2)).mono fun _ r => r.le

end Cubic

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.shape_d
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.slope_d
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.area_d
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.pulse
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.ready
