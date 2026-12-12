import LengthGrowth.ActualFlow.GateMain

/-! L¹ control of the initial trace with the two smooth closing columns.
Linearity is asserted almost everywhere because the trace lies in L². -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join
open Corrector

set_option maxHeartbeats 850000

def massNorm (R : ℝ) (f : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..R, |f x|

theorem massNorm_congr {R : ℝ} (hR : 0 ≤ R) {f g : ℝ → ℝ}
    (he : f =ᵐ[volume.restrict (Ioc 0 R)] g) : massNorm R f = massNorm R g := by
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le hR]
  filter_upwards [he] with x hx
  rw [hx]

private theorem re_mass {R : ℝ} (hR : 0 ≤ R) (u : H) :
    massNorm R (fun x => (u x).re) ≤ Real.sqrt R * ‖u‖ := by
  let f (x : ℝ) := ((|(u x).re| : ℝ) : ℂ)
  have hc : Continuous (fun z : ℂ => ((|z.re| : ℝ) : ℂ)) := by fun_prop
  have h (x : ℝ) : ‖f x‖ ≤ ‖u x‖ := by
    rw [show f x = ((|(u x).re| : ℝ) : ℂ) from rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_abs]
    exact Complex.abs_re_le_norm _
  have hf : MemLp f 2 half :=
    (Lp.memLp u).of_le (hc.comp_aestronglyMeasurable (Lp.memLp u).1)
      (Filter.Eventually.of_forall h)
  have hn : ‖hf.toLp f‖ ≤ ‖u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
    exact h x
  have hi := (interval_L2 hf le_rfl hR).2
  unfold f at hi
  rw [sub_zero, intervalIntegral.integral_ofReal, Complex.norm_real, Real.norm_eq_abs] at hi
  exact (le_abs_self _).trans (hi.trans (mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)))

variable {R M N : ℝ} {w v : ℝ → ℝ}

private theorem re_int (hR : 1 ≤ R) (u : H) :
    IntervalIntegrable (fun x => (u x).re) volume 0 R := by
  have hui := (interval_L2 (Lp.memLp u) le_rfl (zero_le_one.trans hR)).1
  exact ⟨hui.1.re, hui.2.re⟩

theorem start_integrable (hR : 1 ≤ R) (hw : UnitMass R M w) (hv : Normalized R N v)
    (ω C : ℝ) (u : Fin 3 → H) (z : Targets) :
    IntervalIntegrable (startFn R ω C w v u z) volume 0 R := by
  have hf : Continuous (fast w R ω 0) := continuous_const.mul
    (hw.smooth.continuous.comp (continuous_const.sub continuous_id))
  have hg : Continuous (transported v R ω 0) := continuous_const.mul
    (hv.smooth.continuous.comp (continuous_const.sub continuous_id))
  exact ((re_int hR (u 0)).add ((hf.intervalIntegrable _ _).const_mul z.1)).add
    ((hg.intervalIntegrable _ _).const_mul (z.2 - C*z.1))

private theorem start_point (hR : 1 ≤ R) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hw : UnitMass R M w) (hv : Normalized R N v)
    (ω C : ℝ) (u : Fin 3 → H) (z : Targets) (x : ℝ) :
    |startFn R ω C w v u z x| ≤ |(u 0 x).re| + (M+(1+|C|)*N)*‖z‖*R⁻¹ := by
  have hf : |fast w R ω 0 x| ≤ M*R⁻¹ := by
    simpa [fast] using hw.size (R-x) 0 (by decide)
  have hg : |transported v R ω 0 x| ≤ N*R⁻¹ := by
    simpa [transported] using hv.size (R-x) 0 (by decide)
  have ha : |z.1| ≤ ‖z‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le z
  have hb : |z.2| ≤ ‖z‖ := by rw [← Real.norm_eq_abs]; exact norm_snd_le z
  have hz : |z.2 - C*z.1| ≤ (1+|C|)*‖z‖ := by
    rw [add_mul, one_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    exact add_le_add hb (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
  unfold startFn
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_mul (z.2 - C*z.1), add_assoc]
  apply add_le_add le_rfl
  have hp := zero_lt_one.trans_le hR
  rw [mul_comm |z.1|, mul_comm |z.2 - C*z.1|]
  exact (add_le_add (mul_le_mul hf ha (abs_nonneg _) (by positivity))
    (mul_le_mul hg hz (abs_nonneg _) (by positivity))).trans_eq (by ring)

theorem start_bound (hR : 1 ≤ R) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hw : UnitMass R M w) (hv : Normalized R N v)
    (ω C : ℝ) (u : Fin 3 → H) (z : Targets) :
    massNorm R (startFn R ω C w v u z) ≤
      Real.sqrt R * ‖u‖ + (M+(1+|C|)*N) * ‖z‖ := by
  have hp := zero_lt_one.trans_le hR
  let A := (M+(1+|C|)*N) * ‖z‖
  have h₀ : IntervalIntegrable (fun x => |(u 0 x).re|) volume 0 R := by
    simpa only [Real.norm_eq_abs] using (re_int hR (u 0)).norm
  have h₁ : IntervalIntegrable (fun _ => A*R⁻¹) volume (0:ℝ) R := intervalIntegrable_const
  have h₂ : IntervalIntegrable (fun x => |startFn R ω C w v u z x|) volume 0 R := by
    simpa only [Real.norm_eq_abs] using (start_integrable hR hw hv ω C u z).norm
  apply (intervalIntegral.integral_mono_on hp.le h₂ (h₀.add h₁)
    (fun x _ => start_point hR hM hN hw hv ω C u z x)).trans
  rw [intervalIntegral.integral_add h₀ h₁, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    show R * (A * R⁻¹) = A from by field_simp]
  exact add_le_add ((re_mass hp.le (u 0)).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm u 0) (Real.sqrt_nonneg _))) le_rfl

def arcStart (R ω C : ℝ) (w v : ℝ → ℝ) (S : Input →L[ℝ] (Fields × Targets))
    (U : Input →L[ℝ] (Fin 3 → H)) (I : Input) : ℝ → ℝ :=
  startFn R ω C w v (U I) (S I).2

theorem arcStart_sub (R ω C : ℝ) (w v : ℝ → ℝ) (S : Input →L[ℝ] (Fields × Targets))
    (U : Input →L[ℝ] (Fin 3 → H)) (I J : Input) :
    arcStart R ω C w v S U (I-J) =ᵐ[volume.restrict (Ioc 0 R)]
      (arcStart R ω C w v S U I - arcStart R ω C w v S U J) := by
  have hμ : volume.restrict (Ioc 0 R) ≤ half := Measure.restrict_mono (fun _ h => h.1) le_rfl
  filter_upwards [ae_mono hμ (Lp.coeFn_sub (U I 0) (U J 0))] with x hx
  simp only [arcStart, startFn, map_sub, Pi.sub_apply, Prod.snd_sub, Prod.fst_sub,
    hx, Complex.sub_re]
  ring

theorem arcStart_diff_bound (hR : 1 ≤ R) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hw : UnitMass R M w) (hv : Normalized R N v)
    (ω C : ℝ) (S : Input →L[ℝ] (Fields × Targets))
    (U : Input →L[ℝ] (Fin 3 → H)) (I J : Input) :
    massNorm R (arcStart R ω C w v S U I - arcStart R ω C w v S U J) ≤
      Real.sqrt R * ‖U (I-J)‖ + (M+(1+|C|)*N) * ‖(S (I-J)).2‖ := by
  rw [← massNorm_congr (zero_le_one.trans hR) (arcStart_sub R ω C w v S U I J)]
  exact start_bound hR hM hN hw hv ω C _ _

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.start_integrable
#print axioms LengthGrowth.RotatingFront.Rows.Join.start_bound
#print axioms LengthGrowth.RotatingFront.Rows.Join.arcStart_sub
#print axioms LengthGrowth.RotatingFront.Rows.Join.arcStart_diff_bound

