import LengthGrowth.ActualFlow.ChordBound
import LengthGrowth.ActualFlow.ChordTriangle

/-! Symmetrizing before integration recovers a factor one half. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

variable {R D : ℝ} {k f g : ℝ → ℝ}

theorem chord_symmetric (hR : 1 ≤ R) (hk : IntervalIntegrable k volume 0 R)
    (hD : 0 ≤ D) (h : InDisk R D k) (hf : IntervalIntegrable f volume 0 R)
    (hg : IntervalIntegrable g volume 0 R) :
    |remainder R k f - remainder R k g| ≤
      D/2 * (massNorm R f + massNorm R g) * massNorm R (f-g) := by
  let m := fun x => |f x| + |g x|
  let d := fun x => |f x - g x|
  have hm : IntervalIntegrable m volume 0 R := hf.abs.add hg.abs
  have hd : IntervalIntegrable d volume 0 R := (hf.sub hg).abs
  have hi := chord_integrable hk hf
  have hj := chord_integrable hk hg
  have h₀ := zero_le_one.trans hR
  have ha : IntervalIntegrable (fun x => D/2 * (d x * phase R m x + m x * phase R d x))
      volume 0 R :=
    ((hd.mul_continuousOn (phase_continuous hm)).add
      (hm.mul_continuousOn (phase_continuous hd))).const_mul _
  rw [chord_integral hR hk hf,chord_integral hR hk hg,
    show ∀ a b : ℝ, -a - -b = -(a-b) from fun a b => by ring,abs_neg,
    ← intervalIntegral.integral_sub hi hj]
  refine (intervalIntegral.abs_integral_le_integral_abs h₀).trans
    ((intervalIntegral.integral_mono_on h₀ (hi.sub hj).abs ha ?_).trans_eq ?_)
  · intro x hx
    have hu : x ∈ uIcc 0 R := by rwa [uIcc_of_le h₀]
    have e : phase R m x = phase R (fun t => |f t|) x + phase R (fun t => |g t|) x :=
      phase_add_integrable hf.abs hg.abs hu
    have b : |phase R f x - phase R g x| ≤ phase R d x := by
      rw [← phase_sub_integrable hf hg hu]
      exact intervalIntegral.abs_integral_le_integral_abs hx.2
    rw [e]
    exact chord_half (u := f x) (v := g x) hD (h x hx)
      (intervalIntegral.abs_integral_le_integral_abs hx.2)
      (intervalIntegral.abs_integral_le_integral_abs hx.2) b
  · rw [intervalIntegral.integral_const_mul,triangle_product hR hd hm]
    have e : (∫ x in (0:ℝ)..R, m x) = massNorm R f + massNorm R g :=
      intervalIntegral.integral_add hf.abs hg.abs
    rw [e]
    change D/2 * (massNorm R (f-g) * _) = _
    ring

theorem chord_quadratic (hR : 1 ≤ R) (hk : IntervalIntegrable k volume 0 R)
    (hD : 0 ≤ D) (h : InDisk R D k) (hf : IntervalIntegrable f volume 0 R) :
    |remainder R k f| ≤ D/2 * (massNorm R f)^2 := by
  have hz : IntervalIntegrable (0 : ℝ → ℝ) volume 0 R := intervalIntegrable_const
  simpa [remainder,phase,massNorm,cosError,sq,mul_assoc] using chord_symmetric hR hk hD h hf hz


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.chord_symmetric
#print axioms LengthGrowth.RotatingFront.Rows.Join.chord_quadratic
