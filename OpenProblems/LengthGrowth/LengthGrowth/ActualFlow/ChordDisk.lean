import LengthGrowth.ActualFlow.ChordParts

/-! A direction-independent chord radius from the integral deviation of
curvature. Only interval integrability of the curvature is assumed. -/

noncomputable section
open MeasureTheory Set Filter Real
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 800000

private theorem direction_bound {a b B : ℝ} (hB : 0 ≤ B) (hab : a^2 + b^2 ≤ B^2)
    (v : ℝ) : |a * cos v + b * sin v| ≤ B ∧ |-a * sin v + b * cos v| ≤ B := by
  have e : (a * cos v + b * sin v)^2 + (-a * sin v + b * cos v)^2 = a^2 + b^2 := by
    calc
      _ = (a^2 + b^2) * (sin v ^ 2 + cos v ^ 2) := by ring
      _ = _ := by rw [sin_sq_add_cos_sq, mul_one]
  constructor
  · apply le_of_sq_le_sq _ hB
    rw [sq_abs]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (e.le.trans hab)
  · apply le_of_sq_le_sq _ hB
    rw [sq_abs]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (e.le.trans hab)

private theorem circle_primitive {R : ℝ} {k : ℝ → ℝ}
    (hk : IntervalIntegrable k volume 0 R) {x : ℝ} (hx : x ∈ uIcc 0 R) (a b : ℝ) :
    (∫ t in (0:ℝ)..x, k t * (a * cos (phase R k t) + b * sin (phase R k t))) =
      (-a * sin (phase R k x) + b * cos (phase R k x)) -
      (-a * sin (phase R k 0) + b * cos (phase R k 0)) := by
  let P (t : ℝ) := -a * sin (phase R k t) + b * cos (phase R k t)
  have h := phase_ac hk
  have s := ac_contraction h sin abs_sin_sub_sin_le
  have c := ac_contraction h cos abs_cos_sub_cos_le
  have hp : AbsolutelyContinuousOnInterval P 0 R := (s.const_mul (-a)).add (c.const_mul b)
  have sub : uIcc 0 x ⊆ uIcc 0 R := uIcc_subset_uIcc left_mem_uIcc hx
  change _ = P x - P 0
  rw [← (hp.mono sub).integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [phase_deriv_ae hk] with t ht
  intro hy
  have d := ht (sub (uIoc_subset_uIcc hy))
  have e : HasDerivAt P (k t * (a * cos (phase R k t) + b * sin (phase R k t))) t := by
    refine ((d.sin.const_mul (-a)).add (d.cos.const_mul b)).congr_deriv ?_
    ring
  exact e.deriv.symm

theorem chord_direction {R D : ℝ} (hR : 1 ≤ R) {k : ℝ → ℝ}
    (hk : IntervalIntegrable k volume 0 R) (hb : (∫ t in (0:ℝ)..R, |k t - 1|) ≤ D)
    (x : ℝ) (hx : x ∈ Icc 0 R) {a b B : ℝ} (hB : 0 ≤ B) (hab : a^2 + b^2 ≤ B^2) :
    |a * chordCos R k x + b * chordSin R k x| ≤ (2+D)*B := by
  have h : x ∈ uIcc 0 R := by rw [uIcc_of_le (zero_le_one.trans hR)]; exact hx
  have sub : uIcc 0 x ⊆ uIcc 0 R := uIcc_subset_uIcc left_mem_uIcc h
  let g (t : ℝ) := a * cos (phase R k t) + b * sin (phase R k t)
  have ca : ContinuousOn (fun t => cos (phase R k t)) (uIcc 0 x) :=
    continuous_cos.comp_continuousOn ((phase_continuous hk).mono sub)
  have sa : ContinuousOn (fun t => sin (phase R k t)) (uIcc 0 x) :=
    continuous_sin.comp_continuousOn ((phase_continuous hk).mono sub)
  have cg : ContinuousOn g (uIcc 0 x) :=
    (continuousOn_const.mul ca).add (continuousOn_const.mul sa)
  have i : IntervalIntegrable g volume 0 x := cg.intervalIntegrable
  have j : IntervalIntegrable (fun t => k t * g t) volume 0 x :=
    (hk.mono_set sub).mul_continuousOn cg
  have main : |∫ t in (0:ℝ)..x, k t * g t| ≤ 2*B := by
    unfold g
    rw [circle_primitive hk h a b, two_mul]
    exact (abs_sub _ _).trans (add_le_add (direction_bound hB hab _).2
      (direction_bound hB hab _).2)
  have err : |∫ t in (0:ℝ)..x, k t * g t - g t| ≤ D*B := by
    have ic : IntervalIntegrable (fun t => |k t - 1|) volume 0 R :=
      (hk.sub intervalIntegrable_const).abs
    have hb' : (∫ t in (0:ℝ)..x, |k t - 1|) ≤ D :=
      (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (Eventually.of_forall fun _ => abs_nonneg _) ic).trans hb
    refine (intervalIntegral.abs_integral_le_integral_abs hx.1).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb' hB)
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_mono_on hx.1 (j.sub i).abs ((ic.mono_set sub).mul_const B)
    intro t _
    change |k t * g t - g t| ≤ |k t - 1| * B
    rw [← sub_one_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (direction_bound hB hab _).1 (abs_nonneg _)
  have eg : (∫ t in (0:ℝ)..x, g t) = a * chordCos R k x + b * chordSin R k x := by
    unfold g chordCos chordSin
    rw [intervalIntegral.integral_add (ca.intervalIntegrable.const_mul a)
      (sa.intervalIntegrable.const_mul b), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_sub j i, eg] at err
  rw [add_mul]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp main).1, (abs_le.mp err).2],
    by linarith [(abs_le.mp main).2, (abs_le.mp err).1]⟩

theorem chord_disk {R D : ℝ} (hR : 1 ≤ R) {k : ℝ → ℝ}
    (hk : IntervalIntegrable k volume 0 R) (hD : 0 ≤ D)
    (hb : (∫ x in (0:ℝ)..R, |k x - 1|) ≤ D) (x : ℝ) (hx : x ∈ Icc 0 R) :
    (chordCos R k x)^2 + (chordSin R k x)^2 ≤ (2+D)^2 := by
  let a := chordCos R k x
  let b := chordSin R k x
  let B := Real.sqrt (a^2 + b^2)
  have hp : 0 ≤ B := Real.sqrt_nonneg _
  have he : B^2 = a^2 + b^2 := Real.sq_sqrt (by positivity)
  have q := chord_direction hR hk hb x hx hp he.ge
  have h : B^2 ≤ (2+D)*B := by
    rw [he, sq, sq]
    exact (le_abs_self _).trans q
  change a^2 + b^2 ≤ _
  rw [← he]
  rcases hp.eq_or_lt with e | e
  · exact pow_le_pow_left₀ hp (by linarith only [e,hD]) 2
  rw [sq] at h
  exact pow_le_pow_left₀ hp (le_of_mul_le_mul_right h e) 2

#print axioms chord_direction
#print axioms chord_disk

end LengthGrowth.RotatingFront.Rows.Join
