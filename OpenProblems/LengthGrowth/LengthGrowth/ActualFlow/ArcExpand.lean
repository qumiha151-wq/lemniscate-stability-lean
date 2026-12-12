import LengthGrowth.ActualFlow.ArcScalar
import LengthGrowth.ActualFlow.ArcSensor
import LengthGrowth.ActualFlow.ArcVariation

/-! Exact position expansion at a continuous curvature with an L¹ perturbation. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join

def position (R : ℝ) (k : ℝ → ℝ) : ℝ :=
  ∫ x in (0:ℝ)..R, Real.cos (phase R k x)

def remainder (R : ℝ) (k f : ℝ → ℝ) : ℝ :=
  ∫ x in (0:ℝ)..R, cosError (phase R k x) (phase R f x)

theorem phase_add_integrable {R : ℝ} {k f : ℝ → ℝ}
    (hk : IntervalIntegrable k volume 0 R) (hf : IntervalIntegrable f volume 0 R)
    {x : ℝ} (hx : x ∈ uIcc 0 R) :
    phase R (k+f) x = phase R k x + phase R f x := by
  have sub : uIcc x R ⊆ uIcc 0 R := uIcc_subset_uIcc hx right_mem_uIcc
  exact intervalIntegral.integral_add (hk.mono_set sub) (hf.mono_set sub)

theorem phase_add {R : ℝ} {k f : ℝ → ℝ} (hk : Continuous k)
    (hf : IntervalIntegrable f volume 0 R) {x : ℝ} (hx : x ∈ uIcc 0 R) :
    phase R (k+f) x = phase R k x + phase R f x :=
  phase_add_integrable (hk.intervalIntegrable 0 R) hf hx

theorem expand_position {R : ℝ} (hR : 1 ≤ R) {k : ℝ → ℝ} (hk : Continuous k)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 R) :
    position R (k+f) = position R k + (∫ x in (0:ℝ)..R, weight R k x * f x) +
      remainder R k f := by
  have c := phase_cont R hk
  have p := phase_continuous hf
  have h₀ : IntervalIntegrable (fun x => Real.cos (phase R k x)) volume 0 R :=
    (Real.continuous_cos.comp c).intervalIntegrable 0 R
  have h₁ : IntervalIntegrable (fun x => -Real.sin (phase R k x) * phase R f x) volume 0 R :=
    (((Real.continuous_sin.comp c).neg.continuousOn).mul p).intervalIntegrable
  have h₂ : IntervalIntegrable (fun x => cosError (phase R k x) (phase R f x)) volume 0 R :=
    (cosError_cont c.continuousOn p).intervalIntegrable
  rw [position, position, remainder, ← variation hR hk hf, ← intervalIntegral.integral_add h₀ h₁,
    ← intervalIntegral.integral_add (h₀.add h₁) h₂]
  apply intervalIntegral.integral_congr
  intro x hx
  simp only [phase_add hk hf hx, cosError]
  ring

#print axioms phase_add
#print axioms expand_position

end LengthGrowth.RotatingFront.Rows.Join
