import LengthGrowth.ActualFlow.RadialModeBudget

noncomputable section
open Set MeasureTheory
open scoped Interval
namespace LengthGrowth.RadialWiener

/-- Full Fourier-series dissipation obtained from the mode equations and
summable forcing. Both endpoint summability and the integrated four-derivative
gain are conclusions. The frequencies can be those of any cover. -/
theorem wiener_path_budget {ι : Type*} (freq : ι → ℝ) (C G : ι → ℝ → ℂ)
    {a b : ℝ} (hab : a ≤ b)
    (cc : ∀ i, ContinuousOn (C i) (Icc a b)) (gc : ∀ i, ContinuousOn (G i) (Icc a b))
    (ode : ∀ i t, t ∈ Ioo a b → HasDerivAt (C i) (G i t - symbol (freq i) • C i t) t)
    (initial : Summable (fun i => weight (freq i) * ‖C i a‖))
    (forcing : Summable (fun i => weight (freq i) * ∫ t in a..b, ‖G i t‖)) :
    let M := fun i => weight (freq i) * ‖C i b‖
    let H := fun i => weight (freq i)^5 * ∫ t in a..b, ‖C i t‖
    Summable M ∧ Summable H ∧ (∑'i,M i) + (∑'i,H i)/256 ≤
      (∑'i,weight (freq i) * ‖C i a‖) + ∑'i,weight (freq i) * ∫ t in a..b, ‖G i t‖ := by
  let w := fun i => weight (freq i)
  let Cint := fun i => ∫ t in a..b, ‖C i t‖
  let Gint := fun i => ∫ t in a..b, ‖G i t‖
  let M := fun i => w i * ‖C i b‖
  let H := fun i => w i^5 * Cint i
  let R := fun i => w i * ‖C i a‖ + w i * Gint i
  have W (i) : 0 ≤ w i := by dsimp [w,weight]; positivity
  have cpos (i) : 0 ≤ Cint i := intervalIntegral.integral_nonneg hab (fun _ _ => norm_nonneg _)
  have mpos (i) : 0 ≤ M i := mul_nonneg (W i) (norm_nonneg _)
  have hpos (i) : 0 ≤ H i / 256 := div_nonneg (mul_nonneg (pow_nonneg (W i) _) (cpos i)) (by norm_num)
  have rp : Summable R := initial.add forcing
  have rowBound (i) : M i + H i/256 ≤ R i := by
    have gap : w i ^ 4/256 ≤ symbol (freq i) := symbol_gap _
    have sh := complex_mode_budget hab (le_trans (by positivity) gap) (cc i) (gc i) (ode i)
    have sh' := mul_le_mul_of_nonneg_left sh (W i)
    change w i * (‖C i b‖ + symbol (freq i) * Cint i) ≤ w i * (‖C i a‖ + Gint i) at sh'
    dsimp [M,H,R]
    nlinarith [mul_le_mul_of_nonneg_right gap (mul_nonneg (W i) (cpos i))]
  have ms : Summable M := Summable.of_nonneg_of_le mpos (fun i => (le_add_of_nonneg_right (hpos i)).trans (rowBound i)) rp
  have hs : Summable (fun i => H i/256) := Summable.of_nonneg_of_le hpos
    (fun i => (le_add_of_nonneg_left (mpos i)).trans (rowBound i)) rp
  have hS : Summable H := by
    have eq : H = (fun i => 256*(H i/256)) := by funext i; ring
    rw [eq]
    exact hs.mul_left 256
  refine ⟨ms,hS,?_⟩
  have cmp := (ms.add hs).tsum_le_tsum rowBound rp
  rw [ms.tsum_add hs,initial.tsum_add forcing] at cmp
  simpa only [M,H,w,Cint,div_eq_mul_inv,tsum_mul_right] using cmp

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.wiener_path_budget
