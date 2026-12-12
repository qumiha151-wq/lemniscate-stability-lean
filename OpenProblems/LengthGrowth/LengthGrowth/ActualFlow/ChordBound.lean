import LengthGrowth.ActualFlow.ChordParts
import LengthGrowth.ActualFlow.ChordScalar

/-! A geometric estimate for arbitrary integrable curvatures. Its
constant is the maximum displacement from the start of the arc. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

variable {R D : ℝ} {k f g : ℝ → ℝ}

def InDisk (R D : ℝ) (k : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc 0 R, (chordCos R k x)^2 + (chordSin R k x)^2 ≤ D^2

theorem InDisk.sensor (h : InDisk R D k) (hD : 0 ≤ D) (x : ℝ) (hx : x ∈ Icc 0 R) :
    |∫ r in (0:ℝ)..x, Real.sin (phase R k r)| ≤ D := by
  change |chordSin R k x| ≤ D
  nlinarith [h x hx,sq_nonneg (chordCos R k x),sq_abs (chordSin R k x)]

theorem chord_remainder (hR : 1 ≤ R) (hk : IntervalIntegrable k volume 0 R)
    (hD : 0 ≤ D) (h : InDisk R D k) (hf : IntervalIntegrable f volume 0 R)
    (hg : IntervalIntegrable g volume 0 R) :
    |remainder R k f - remainder R k g| ≤
      D * (massNorm R f + massNorm R g) * massNorm R (f-g) := by
  let X := massNorm R f
  let Y := massNorm R g
  let Z := massNorm R (f-g)
  have h₀ := zero_le_one.trans hR
  have hi := chord_integrable hk hf
  have hj := chord_integrable hk hg
  have hb : IntervalIntegrable (fun x => |(f-g) x| * X) volume 0 R :=
    (hf.sub hg).abs.mul_const _
  have hc : IntervalIntegrable (fun x => |g x| * Z) volume 0 R :=
    hg.abs.mul_const _
  have ha : IntervalIntegrable (fun x => D * (|(f-g) x| * X + |g x| * Z)) volume 0 R :=
    (hb.add hc).const_mul _
  rw [chord_integral hR hk hf,chord_integral hR hk hg,show ∀ a b : ℝ, -a - -b = -(a-b) from fun a b => by ring,abs_neg,
    ← intervalIntegral.integral_sub hi hj]
  refine (intervalIntegral.abs_integral_le_integral_abs h₀).trans
    ((intervalIntegral.integral_mono_on h₀ (hi.sub hj).abs ha ?_).trans_eq ?_)
  · intro x hx
    obtain ⟨hu,hv,hw⟩ := phase_diff_bounds hR hx hf hg
    exact chord_euclidean (u := f x) (v := g x) hD (h x hx) hu hv hw
  · rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hb hc,
      intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const]
    change D * (Z*X + Y*Z) = D*(X+Y)*Z
    ring


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.chord_remainder
