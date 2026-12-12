import LengthGrowth.ActualFlow.ScaleSource

/-! The two residuals agree exactly. In particular the equation for the
length is used only algebraically in the equation for the curvature. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching


variable {a : Profile} {L b : ℝ → ℝ} {k : ℝ → ℝ → ℝ} {t : ℝ}

theorem length_equation (a : Profile) (hL : 1 ≤ L t) (hb : |b t| ≤ 1/2)
    (hl : HasDerivAt L a.w t) (k : ℝ → ℝ → ℝ) :
    HasDerivAt b (lengthRate a (L t) (b t) (pulled a L b k t)) t ↔
    HasDerivAt (fun r => L r + b r) (-G (k t) (L t+b t)) t := by
  rw [lengthRate,driftEnd,restore_pulled a L b k hL hb]
  constructor
  · intro d
    exact (hl.add d).congr_deriv (by ring)
  · intro d
    have he : (fun r => L r + b r) - L = b := by funext r; simp
    have hs := d.sub hl
    rwa [he] at hs

theorem scale_residual (h : Matching.Front a) (hL : 1 ≤ L t)
    (hb : |b t| ≤ 1/2) (hs : 1 ≤ L t + b t)
    (hl : HasDerivAt L a.w t) (he : HasDerivAt (fun r => L r + b r) (-G (k t) (L t+b t)) t)
    (hv : ContDiff ℝ 4 (pulled a L b k t)) (h₀ : pulled a L b k t 0 = 0)
    (x : ℝ) (hk : DifferentiableAt ℝ (Function.uncurry k) (t, stretch (L t) (b t) * x)) :
    let v := pulled a L b k t
    let s := stretch (L t) (b t) * x
    deriv (fun r => pulled a L b k r x) t - referenceOp a (L t) v x -
        scaleSource a (L t) (b t) v x = deriv (fun r => k r s) t - B (k t) s := by
  have hz := source_identity h hs hv h₀ x
  dsimp only [driftEnd] at hz
  rw [restore_pulled a L b k hL hb] at hz
  dsimp only
  rw [sub_sub, hz,pulled_deriv a hL hb hl he x hk]
  ring

theorem stretch_range {r c : ℝ} (hr : 1 ≤ r) (hc : |c| ≤ 1/2) {P : ℝ → Prop} :
    (∀ x ∈ Icc 0 r, P (stretch r c * x)) ↔ ∀ s ∈ Icc 0 (r+c), P s := by
  refine ⟨fun h s hs => ?_,fun h _ hx => h _ (stretch_maps hr hc hx)⟩
  have hp := stretch_pos hr hc
  have hx : s / stretch r c ∈ Icc (0:ℝ) r :=
    ⟨div_nonneg hs.1 hp.le,(div_le_iff₀ hp).mpr (by rw [mul_comm,stretch_mul hr]; exact hs.2)⟩
  simpa only [mul_div_cancel₀ _ hp.ne'] using h _ hx


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.length_equation
#print axioms LengthGrowth.RotatingFront.Rows.Join.scale_residual
