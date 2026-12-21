import LengthGrowth.TwoEnds.WaveHeight

/-! # Continuous half-line curves representing every spatial derivative -/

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

theorem envelope_mem (k : η < 1/8) : MemLp (fun t => exp ((η-1/8)*t)) 2 half := by
  rw [memLp_two_iff_integrable_sq (Continuous.aestronglyMeasurable (by fun_prop))]
  have eq (t : ℝ) : exp ((η-1/8)*t)^2 = exp ((2*(η-1/8))*t) := by
    rw [sq,← exp_add]
    congr 1
    ring
  simp_rw [eq]
  exact integrableOn_exp_mul_Ioi (by linarith) 0

def duration (k : η < 1/8) : ℝ := ‖(envelope_mem k).toLp _‖

theorem curve_toLp (k : η < 1/8) {u : ℝ → H} (hc : Continuous u)
    (hn : ∀ t, 0 ≤ t → ‖u t‖ ≤ A * exp ((η-1/8)*t)) :
    ∃ f : Forcing, ⇑f =ᵐ[half] u ∧ ‖f‖ ≤ A * duration k := by
  have v := envelope_mem k
  have h : MemLp u 2 half := by
    apply (v.const_mul A).mono' hc.aestronglyMeasurable
    filter_upwards [half_pos] with t ht
    exact hn t ht.le
  refine ⟨h.toLp _,h.coeFn_toLp,Lp.norm_le_mul_norm_of_ae_le_mul ?_⟩
  filter_upwards [h.coeFn_toLp,v.coeFn_toLp,half_pos] with t e s ht
  rw [e,s,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact hn t ht.le

theorem wave_curve (hl : 1 ≤ l) (hw : 0 ≤ a.w) (z : Targets) (hi : i ≤ 4) :
    ∃ u : ℝ → H, Continuous u ∧ ∀ t, ⇑(u t) =ᵐ[half]
      fun x => (wave p W z i (max t 0) x : ℂ) := by
  let f (t x : ℝ) := (wave p W z i (max t 0) x : ℂ)
  have hc : Continuous (Function.uncurry f) :=
    Complex.continuous_ofReal.comp ((wave_cont p W z hi).comp
      ((continuous_fst.max continuous_const).prodMk continuous_snd))
  have hz : Continuous (lengthAt l a.w) := by unfold lengthAt; fun_prop
  refine continuous_slices hc hz ?_
  intro t x hx
  have h : lengthAt l a.w (max t 0) ≤ x := by simpa [lengthAt] using hx
  rw [wave_zero p W hl hw z i (le_max_right _ _) (.inr h),Complex.ofReal_zero]

end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.envelope_mem
#print axioms LengthGrowth.TwoEnds.Closing.curve_toLp
#print axioms LengthGrowth.TwoEnds.Closing.wave_curve
