import LengthGrowth.ActualFlow.WavePrimitive
import LengthGrowth.ActualFlow.WaveDiff

/-! A uniform Taylor estimate on arcs whose curvature differs from
one by a bounded L¹ amount. Neither the estimate nor the allowed size
of the L¹ perturbation deteriorates on long circular arcs. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

variable {R D : ℝ} {k f g : ℝ → ℝ}

private theorem abs_int {j : ℝ → ℝ} (hj : IntervalIntegrable j volume 0 R) :
    IntervalIntegrable (fun x => |j x|) volume 0 R := by
  simpa only [Real.norm_eq_abs] using hj.norm

theorem wave_term_diff (hR : 1 ≤ R) (hk : Continuous k)
    (hD : (∫ x in (0:ℝ)..R, |k x-1|) ≤ D)
    (hf : IntervalIntegrable f volume 0 R) (hg : IntervalIntegrable g volume 0 R) :
    |(∫ x in (0:ℝ)..R, waveTerm R k f x) - (∫ x in (0:ℝ)..R, waveTerm R k g x)| ≤
      (1+D) * (massNorm R f + massNorm R g) * massNorm R (f-g) := by
  let X := massNorm R f
  let Y := massNorm R g
  let Z := massNorm R (f-g)
  have hx : 0 ≤ X := mass_nonneg hR _
  have hy : 0 ≤ Y := mass_nonneg hR _
  have hz : 0 ≤ Z := mass_nonneg hR _
  have h₀ := zero_le_one.trans hR
  have hi := wave_integrable hk hf
  have hj := wave_integrable hk hg
  have ha : IntervalIntegrable (fun x => |k x-1| * ((X+Y)*Z)) volume 0 R :=
    ((hk.sub continuous_const).abs.intervalIntegrable 0 R).mul_const _
  have hb : IntervalIntegrable (fun x => |(f-g) x| * X) volume 0 R :=
    (abs_int (hf.sub hg)).mul_const _
  have hc : IntervalIntegrable (fun x => |g x| * Z) volume 0 R :=
    (abs_int hg).mul_const _
  rw [← intervalIntegral.integral_sub hi hj]
  refine (intervalIntegral.abs_integral_le_integral_abs h₀).trans
    ((intervalIntegral.integral_mono_on h₀ (abs_int (hi.sub hj)) ((ha.add hb).add hc) ?_).trans ?_)
  · intro x hx'
    obtain ⟨hu,hv,hw⟩ := phase_diff_bounds hR hx' hf hg
    exact wave_point (u := f x) (v := g x) (a := phase R k x) (p := k x) hu hv hw
  · rw [intervalIntegral.integral_add (ha.add hb) hc,intervalIntegral.integral_add ha hb,
      intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const]
    change _ * ((X+Y)*Z) + Z*X + Y*Z ≤ (1+D)*(X+Y)*Z
    have m := mul_le_mul_of_nonneg_right hD (show 0 ≤ (X+Y)*Z by positivity)
    linarith only [m]

theorem uniform_remainder (hR : 1 ≤ R) (hk : Continuous k)
    (hD : (∫ x in (0:ℝ)..R, |k x-1|) ≤ D)
    (hf : IntervalIntegrable f volume 0 R) (hg : IntervalIntegrable g volume 0 R) :
    |remainder R k f - remainder R k g| ≤
      (2+D) * (massNorm R f + massNorm R g) * massNorm R (f-g) := by
  obtain ⟨hu,hv,hw⟩ := phase_diff_bounds hR (x := 0) ⟨le_rfl,zero_le_one.trans hR⟩ hf hg
  have hs := (sinError_diff (phase R k 0) _ _).trans
    (mul_le_mul (add_le_add hu hv) hw (abs_nonneg _) (add_nonneg (mass_nonneg hR _) (mass_nonneg hR _)))
  rw [wave_integral hR hk hf,wave_integral hR hk hg,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add hs (wave_term_diff hR hk hD hf hg)).trans_eq (by ring))


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.uniform_remainder
