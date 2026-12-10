import LengthGrowth.ActualFlow.RadialFourierLength
import LengthGrowth.ActualFlow.RadialGroupedProduct
import LengthGrowth.ActualFlow.RadialCoefficientCalculus

noncomputable section
open Set AddCircle
namespace LengthGrowth.RadialWiener.Coefficients

theorem physical_wave (n : ℤ) (s : ℝ) : fourier n (s:AddCircle period)=radialWave (n:ℝ) s := by
  rw [fourier_coe_apply]
  unfold radialWave axis period
  congr 1
  push_cast
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hp]

/-- Classical Fourier inversion with the paper's physical angular phase.
The periodic field is recovered from its integral coefficients on all ℝ. -/
theorem invert_coeff (g : ℝ → ℂ) (cg : Continuous g) (pg : Function.Periodic g period)
    (s : Summable (fun n => ‖coeff g n‖)) (x : ℝ) :
    g x = ∑'n, coeff g n * radialWave (n:ℝ) x := by
  let _ : Fact (0 < period) := ⟨period_pos⟩
  have ends : g 0 = g period := by simpa only [zero_add] using (pg 0).symm
  let G : C(AddCircle period,ℂ) := ⟨liftIco period 0 g,liftIco_zero_continuous ends cg.continuousOn⟩
  have cf (n : ℤ) : fourierCoeff G n=coeff g n := by
    change fourierCoeff (liftIco period 0 g) n=fourierCoeffOn period_pos g n
    convert! (fourierCoeff_liftIco_eq (T:=period) (a:=0) g n) using 2
    simp
  have cs : Summable (fourierCoeff G) := by rw [funext cf];exact s.of_norm
  let field := fun y : ℝ => ∑'n,coeff g n * radialWave (n:ℝ) y
  have fund (y) (hy : y ∈ Ico 0 period) : g y=field y := by
    have cp := (has_pointwise_sum_fourier_series_of_summable cs (y:AddCircle period)).tsum_eq.symm
    change liftIco period 0 g (y:AddCircle period) = ∑'n,fourierCoeff G n • fourier n (y:AddCircle period) at cp
    rw [liftIco_zero_coe_apply hy] at cp
    simpa only [cf,smul_eq_mul,physical_wave,field] using cp
  have per : Function.Periodic field period := by
    intro y
    apply tsum_congr;intro n
    simp only [←physical_wave,AddCircle.coe_add_period]
  obtain ⟨y,hy,e⟩ := (pg.sub per).exists_mem_Ico₀ period_pos x
  exact sub_eq_zero.mp (e.trans (sub_eq_zero.mpr (fund y hy)))

/-- In an m-fold polar graph, the physical height at y is reconstructed
using n/m exactly. The data are the integral coefficients of x↦h(mx). -/
theorem height_at_physical_angle (g : ℝ → ℂ) (cg : Continuous g)
    (pg : Function.Periodic g period) (s : Summable (fun n => ‖coeff g n‖))
    (m y : ℝ) : (g (y/m)).re = radialHeight (coverFreq m) (coeff g) y := by
  rw [invert_coeff g cg pg s (y/m)]
  have equal (n : ℤ) : radialWave (n:ℝ) (y/m) = radialWave (coverFreq m n) y := by
    unfold radialWave coverFreq
    congr 1
    ring
  simp_rw [equal]
  have ss : Summable (fun n => coeff g n * radialWave (coverFreq m n) y) := by
    apply Summable.of_norm
    simpa only [radialWave,norm_mul,axis_norm,mul_one] using s
  exact (Complex.reCLM.hasSum ss.hasSum).tsum_eq.symm

end LengthGrowth.RadialWiener.Coefficients
#print axioms LengthGrowth.RadialWiener.Coefficients.height_at_physical_angle
