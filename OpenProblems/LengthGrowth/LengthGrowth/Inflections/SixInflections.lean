import LengthGrowth.Inflections.Translation

/-! # A smooth zero-turning free elastic flow with exactly six simple inflections at all times -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open LengthGrowth.RotatingFront.Rows
open LengthGrowth.RotatingFront.Rows.Join

open Asymptotics

theorem loopClock_top : Tendsto loopClock atTop atTop := by
  have u : Tendsto (fun t : ℝ => Real.exp 2 + 2*t) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop (by norm_num))
  exact (Real.tendsto_log_atTop.comp u).atTop_div_const (by norm_num)

theorem six_inflections :
    ∃ (X Y θ K P S V : ℝ → ℝ → ℝ) (ω₀ : ℝ),
      FreeLoop X Y θ K P S V ∧
      (∀ p : ℝ × ℝ, 0 ≤ p.1 →
        ContDiffAt ℝ ∞ (Function.uncurry X) p ∧ ContDiffAt ℝ ∞ (Function.uncurry Y) p) ∧
      (∀ t, 0 ≤ t → SixSimple (K t)) ∧
      (115035/10^6 < ω₀ ∧ ω₀ < 115036/10^6) ∧
      Tendsto (fun t : ℝ => planeLength (X t) (Y t) /
        (t^((1:ℝ)/4) * Real.log t)) atTop (𝓝 (2 * 2^((1:ℝ)/4) * ω₀)) ∧
      Tendsto (fun t : ℝ => planeLength (X t) (Y t) / t^((1:ℝ)/4)) atTop atTop := by
  obtain ⟨a,ha,c⟩ := clear_profile
  obtain ⟨C,R,B,η,l,W,Q,h,good⟩ := evolving ha c
  have u := h.flow
  obtain ⟨Z,hz,hl⟩ := u.labels_exist
  have hf := u.pure_flow hz hl
  have hj := hf.joint_smooth (u.futureX hz) (u.futureY hz) (u.futureSpeed hz)
  obtain ⟨b,i⟩ := eventually_atTop.mp ((eventually_gt_atTop (0:ℝ)).and (loopClock_top.eventually good))
  have p := (i b le_rfl).1
  have g := later_growth u hl hf p.le
  refine ⟨_,_,_,_,_,_,_,a.w,later p.le hf,
    fun z j => ⟨later_smooth p hj.1 z j,later_smooth p hj.2 z j⟩,?_,ha.freq,g,?_⟩
  · intro t ht
    have k := i (t+b) (by linarith)
    exact material_six u hl k.1.le k.2
  have hp := h.positive
  exact growth_diverges (by positivity) g

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.six_inflections
