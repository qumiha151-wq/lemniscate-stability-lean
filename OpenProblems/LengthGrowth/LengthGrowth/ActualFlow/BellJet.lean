import LengthGrowth.ActualFlow.BellInput

/-! Identify the physical derivatives of the excess with the three
reference columns. Only the second derivative needs the open interval
and the full-measure set of time slices. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join.ReadFamily
set_option maxHeartbeats 750000

variable {a : Profile} {R D η K M N J ρ F T : ℝ}
  (S : ReadFamily a R D η K M N J ρ F T) {g : Forcing}

private theorem excess_deriv (L b : ℝ) (g : Forcing) (t : ℝ) :
    deriv (excess a L b (S.u g t)) = fun y =>
      deriv (truncated a (L+b) - a.k) y + S.ux g t (y/stretch L b) / stretch L b := by
  have hd := ((truncated_smooth a (L+b)).sub a.smooth.1).differentiable (by simp)
  funext y
  have h : HasDerivAt (physical (stretch L b) (S.u g t))
      (S.ux g t (y/stretch L b)/stretch L b) y := by
    have e := (S.init.P.path_deriv S.init.modes g t (y/stretch L b)).comp y
      ((hasDerivAt_id' y).div_const (stretch L b))
    exact e.congr_deriv (by rw [mul_one_div]; rfl)
  exact ((hd y).hasDerivAt.add h).deriv

theorem pen_first (hg : readBall a R D η K M N J ρ g) (t x : ℝ) :
    let L := lengthAt R a.w t
    let b := S.offset g t
    let m := stretch L b
    let U := excess a L b (S.u g t)
    U (m*x) = S.pen g t 0 x ∧ deriv U (m*x) = S.pen g t 1 x := by
  let L := lengthAt R a.w t
  let b := S.offset g t
  let m := stretch L b
  let f := truncated a (L+b) - a.k
  have hm : 0 < m := stretch_pos ((by norm_num : (1:ℝ) ≤ 2).trans (S.domain.ready.long t))
    ((S.law hg).small t)
  constructor
  · change f (m*x) + S.u g t (m*x/m) = iteratedDeriv 0 f (m*x) + m⁻¹^0 * S.u g t x
    rw [mul_div_cancel_left₀ _ hm.ne',iteratedDeriv_zero,pow_zero,one_mul]
  · change deriv (excess a L b (S.u g t)) (m*x) =
      iteratedDeriv 1 f (m*x) + m⁻¹^1 * S.ux g t x
    rw [S.excess_deriv L b g t,iteratedDeriv_one,pow_one]
    change deriv f (m*x) + S.ux g t (m*x/m) / m = deriv f (m*x) + m⁻¹*S.ux g t x
    rw [mul_div_cancel_left₀ _ hm.ne',div_eq_inv_mul]

theorem pen_jet (_ha : Matching.Front a) (hg : readBall a R D η K M N J ρ g) :
    ∀ᵐ t ∂half,
      let L := lengthAt R a.w t
      let b := S.offset g t
      let m := stretch L b
      let U := excess a L b (S.u g t)
      ∀ x ∈ Ioo 0 L, U (m*x) = S.pen g t 0 x ∧ deriv U (m*x) = S.pen g t 1 x ∧
        deriv (deriv U) (m*x) = S.pen g t 2 x := by
  filter_upwards [S.init.P.path_second S.init.modes g] with t ht
  let L := lengthAt R a.w t
  let b := S.offset g t
  let m := stretch L b
  let f := truncated a (L+b) - a.k
  have hm : 0 < m := stretch_pos ((by norm_num : (1:ℝ) ≤ 2).trans (S.domain.ready.long t))
    ((S.law hg).small t)
  have hf : ContDiff ℝ 2 f := contDiff_infty.mp ((truncated_smooth a (L+b)).sub a.smooth.1) 2
  have hd : ContDiff ℝ 1 (deriv f) := hf.deriv'
  dsimp only
  intro x hx
  obtain ⟨e₀,e₁⟩ := S.pen_first hg t x
  refine ⟨e₀,e₁,?_⟩
  have hp : HasDerivAt (fun y => S.ux g t (y/m)/m)
      (m⁻¹^2 * S.init.P.upper g 0 t x) (m*x) := by
    have h : HasDerivAt (S.ux g t) (S.init.P.upper g 0 t x) (m*x/m) := by
      rw [mul_div_cancel_left₀ _ hm.ne']
      exact ht x hx
    apply ((h.comp (m*x) ((hasDerivAt_id' (m*x)).div_const m)).div_const m).congr_deriv
    ring
  change deriv (deriv (excess a L b (S.u g t))) (m*x) =
    iteratedDeriv (1+1) f (m*x) + m⁻¹^2 * S.init.P.upper g 0 t x
  rw [S.excess_deriv L b g t,iteratedDeriv_succ,iteratedDeriv_one]
  exact (((hd.differentiable one_ne_zero) (m*x)).hasDerivAt.add hp).deriv

#print axioms pen_first
#print axioms pen_jet

end LengthGrowth.RotatingFront.Rows.Join.ReadFamily
