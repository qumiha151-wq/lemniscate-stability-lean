import LengthGrowth.TwoEnds.WaveLinearity

/-! # The five spatial rows of the right-arm control -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Join Corrector
open Real
open LengthGrowth.Inflections
namespace Closing

variable {a : Profile} {m l R D C : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

variable {w η A B M N : ℝ} {ψ φ : ℝ → ℝ}

variable {P : Loads → PairFields → Prop}

variable {S : Loads →L[ℝ] PairFields}
variable (p : Side a l D) (q : Side a m D)

variable (W : Pulses l M N a.w η)

variable {i : ℕ} {t x : ℝ} {z : Targets}

structure PulseRows (k : η < 1/8) where
  X : Targets →L[ℝ] (Fin 5 → Forcing)
  path : Targets → ℝ → Fin 5 → H
  cont : ∀ z, Continuous (path z)
  slice : ∀ z t, 0 ≤ t → ∀ i : Fin 5, ⇑(path z t i) =ᵐ[half] castWave p W z i t
  matchRows : ∀ z, ∀ᵐ t ∂half, ∀ i : Fin 5, X z i t = path z t i
  path_norm : ∀ z t, ‖path z t‖ ≤ height D M N * (‖z‖ / sqrt l)
  row_norm : ∀ z (i : Fin 5), ‖X z i‖ ≤ height D M N * (‖z‖ / sqrt l) * duration k

theorem pulse_rows (hl : 1 ≤ l) (hw : 0 ≤ a.w) (hu : a.w ≤ 1)
    (d : 0 ≤ D) (b : 0 ≤ M) (c : 0 ≤ N) (k : η < 1/8) :
    Nonempty (PulseRows p W k) := by
  choose u cu eu using fun (i : Fin 5) z => wave_curve p W hl hw z (i := i) (by omega)
  have en (i : Fin 5) (z : Targets) (t : ℝ) :
      ‖u i z t‖ ≤ height D M N * (‖z‖ / sqrt l) * exp ((η-1/8)*max t 0) :=
    wave_height p W hl hw hu b c (i := i) (by omega) (le_max_right _ _) (eu i z t)
  choose F eF nF using fun (i : Fin 5) z => curve_toLp k (cu i z) (A := height D M N *
    (‖z‖ / sqrt l)) (fun t h => by simpa only [max_eq_left h] using en i z t)
  have reads (i : Fin 5) (z : Targets) : Reads (F i z) (castWave p W z i) := by
    filter_upwards [eF i z,half_pos] with t ht hp
    rw [ht]
    have Y := eu i z t
    rw [max_eq_left hp.le] at Y
    exact Y
  choose G eG using fun i => wave_linear p W (reads i)
  refine ⟨ContinuousLinearMap.pi G,fun z t i => u i z t,
    fun z => continuous_pi (fun i => cu i z),?_,?_,?_,?_⟩
  · intro z t ht i
    have Y := eu i z t
    rw [max_eq_left ht] at Y
    exact Y
  · intro z
    filter_upwards [ae_all_iff.mpr (fun i => eF i z)] with t ht
    intro i
    change G i z t = u i z t
    rw [eG,ht]
  · intro z t
    have a₀ := height_nn d b c
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    exact (en i z t).trans (mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_max_right _ _))))
  · intro z i
    change ‖G i z‖ ≤ _
    rw [eG]
    exact nF i z

end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.pulse_rows
