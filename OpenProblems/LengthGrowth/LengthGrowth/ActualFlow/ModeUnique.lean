import LengthGrowth.ActualFlow.ModePowers
import LengthGrowth.ActualFlow.ModeDense
import LengthGrowth.ActualFlow.ModeAbsolute

/-! Completeness for continuous data on the closed interval. Multiplying
by the lowest sine removes the left endpoint from the density argument.
Continuity recovers that endpoint at the end. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {u v : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {T R ω : ℝ} {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
variable {l : ℝ → ℝ}

theorem mode_unique (hu : Continuous u) (hv : Continuous v)
    (he : ∀ i, modePair u (modeSin (mode_freq i)) = modePair v (modeSin (mode_freq i))) :
    EqOn u v (Icc 0 1) := by
  have hh (i : ℕ) : modePair (u-v) (fun z => Real.sin (mode_freq i*z)) = 0 := by
    let e := modeSin (mode_freq i)
    have hi := read_mem (modeSin_cont (mode_freq i)) 1
    change (∫ z in Ioc (0:ℝ) 1, (u - v) z * e z) = 0
    simp only [Pi.sub_apply,sub_mul]
    rw [integral_sub (f := fun z => u z*e z) (g := fun z => v z*e z)
      ((read_mem hu 1).integrable_mul hi) ((read_mem hv 1).integrable_mul hi)]
    exact sub_eq_zero.mpr (he i)
  have hd := mode_dense ((hu.sub hv).mul (modeSin_cont (mode_freq 0)))
    (mode_powers (hu.sub hv) hh)
  have ha : u =ᵐ[volume.restrict (Icc 0 1)] v := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    have hx : mode_freq 0*z < Real.pi := by
      have h₀ : mode_freq 0 = Real.pi/2 := by norm_num [mode_freq]; ring
      rw [h₀]
      nlinarith [Real.pi_pos,hz.2]
    have hp := Real.sin_pos_of_pos_of_lt_pi
      (mul_pos (zero_lt_one.trans_le (mode_freq_ge 0)) hz.1) hx
    have hh : (u z-v z) * Real.sin (mode_freq 0*z) = 0 :=
      hd z (Ioc_subset_Icc_self hz)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hp.ne')
  exact Measure.eqOn_Icc_of_ae_eq volume zero_ne_one ha hu.continuousOn hv.continuousOn

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.mode_unique
