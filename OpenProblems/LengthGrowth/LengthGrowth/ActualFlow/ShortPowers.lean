import LengthGrowth.ActualFlow.RotatingCertificate
import LengthGrowth.ActualFlow.ShortFlux

/-! Half-line balance laws for a rotating profile. -/

noncomputable section
open Filter Topology
namespace LengthGrowth.RotatingFront.Matching.Front

/-- Tangential and normal coordinates of the position recovered by inverting
the constant map X ↦ X/2 - w i X on the vector G T - F N. -/
def qX (a : Profile) (s : ℝ) : ℝ :=
  (a.G s / 2 + a.w * a.F s) / (1 / 4 + a.w ^ 2)

def hX (a : Profile) (s : ℝ) : ℝ :=
  (a.w * a.G s - a.F s / 2) / (1 / 4 + a.w ^ 2)

variable {a : Profile}

theorem qX_deriv (a : Profile) (s : ℝ) :
    HasDerivAt (qX a) (1 + a.k s * hX a s) s := by
  apply ((((a.dG s).div_const 2).add ((a.dF s).const_mul a.w)).div_const
    (1 / 4 + a.w ^ 2)).congr_deriv
  unfold hX
  have hc : 0 < 1 / 4 + a.w ^ 2 := by positivity
  field_simp
  ring

theorem hX_deriv (a : Profile) (s : ℝ) :
    HasDerivAt (hX a) (-(a.k s * qX a s)) s := by
  apply ((((a.dG s).const_mul a.w).sub ((a.dF s).div_const 2)).div_const
    (1 / 4 + a.w ^ 2)).congr_deriv
  unfold qX
  ring

private def moment (a : Profile) (s : ℝ) : ℝ :=
  qX a s * a.p s - hX a s * (a.k s)^2 / 2 - a.k s

private theorem moment_deriv (s : ℝ) :
    HasDerivAt (moment a) (qX a s * a.F s) s := by
  apply ((((qX_deriv a s).mul (a.dp s)).sub
    (((hX_deriv a s).mul ((a.dk s).pow 2)).div_const 2)).sub (a.dk s)).congr_deriv
  simp only [Pi.pow_apply]
  ring

variable (h : Front a)
include h

theorem projection_limits :
    Tendsto (qX a) atTop (𝓝 0) ∧ Tendsto (hX a) atTop (𝓝 (-1)) := by
  obtain ⟨_, _, hf, hg⟩ := h.limits
  have hc : 0 < 1 / 4 + a.w ^ 2 := by positivity
  have q := ((hg.div_const 2).add (hf.const_mul a.w)).div_const (1 / 4 + a.w ^ 2)
  have r := ((hg.const_mul a.w).sub (hf.div_const 2)).div_const (1 / 4 + a.w ^ 2)
  rw [show (-a.w / 2 + a.w * (1 / 2)) / (1 / 4 + a.w ^ 2) = 0 by
    rw [show -a.w / 2 + a.w * (1 / 2) = 0 by ring, zero_div]] at q
  rw [show (a.w * -a.w - 1 / 2 / 2) / (1 / 4 + a.w ^ 2) = -1 by
    field_simp; ring] at r
  exact ⟨q, r⟩

/-- The moment primitive is zero at the origin and tends to -1/2. -/
theorem half_qF :
    Tendsto (fun s => ∫ x in (0:ℝ)..s, qX a x * a.F x) atTop (𝓝 (-1/2)) := by
  obtain ⟨hq, hr⟩ := h.projection_limits
  obtain ⟨hk, hp, _, _⟩ := h.limits
  have lim := ((hq.mul hp).sub ((hr.mul (hk.pow 2)).div_const 2)).sub hk
  rw [show (0:ℝ) * 0 - (-1) * 1^2 / 2 - 1 = -1/2 by norm_num] at lim
  have cq : Continuous (qX a) := continuous_iff_continuousAt.mpr fun x =>
    (qX_deriv a x).continuousAt
  have cf : Continuous a.F := continuous_iff_continuousAt.mpr fun x => (a.dF x).continuousAt
  have h0 : moment a 0 = 0 := by simp [moment, qX, h.origin.1, h.origin.2.1, h.origin.2.2]
  apply lim.congr'
  filter_upwards with s
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => moment_deriv (a := a) x)
    ((cq.mul cf).intervalIntegrable ..), h0, sub_zero]
  rfl

/-- The difference between the local stretching and its limiting value is
the derivative of minus the tangential component. -/
theorem half_kF :
    Tendsto (fun s => ∫ x in (0:ℝ)..s, a.k x * a.F x - 1/2) atTop (𝓝 a.w) := by
  have ck : Continuous a.k := continuous_iff_continuousAt.mpr fun x => (a.dk x).continuousAt
  have cf : Continuous a.F := continuous_iff_continuousAt.mpr fun x => (a.dF x).continuousAt
  have lim := h.limits.2.2.2.neg
  rw [neg_neg] at lim
  apply lim.congr'
  filter_upwards with s
  have hd (x : ℝ) : HasDerivAt (fun y => -a.G y) (a.k x * a.F x - 1/2) x := by
    exact (a.dG x).neg.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (((ck.mul cf).sub continuous_const).intervalIntegrable ..), h.origin.2.2]
  simp

/-- The excess of squared elastic force over the circular contribution. -/
theorem half_power :
    Tendsto (fun s => ∫ x in (0:ℝ)..s, (a.F x)^2 - (a.k x)^2/4)
      atTop (𝓝 (-a.w/2)) := by
  have ck : Continuous a.k := continuous_iff_continuousAt.mpr fun x => (a.dk x).continuousAt
  have cf : Continuous a.F := continuous_iff_continuousAt.mpr fun x => (a.dF x).continuousAt
  have ce : Continuous (fun x => excess (a.k x) (a.F x)) := by unfold excess; fun_prop
  have ca : Continuous (fun x => (a.k x * a.F x - 1/2) / 2) := by fun_prop
  have lim := h.half_excess.add (h.half_kF.div_const 2)
  rw [show -a.w + a.w / 2 = -a.w / 2 by ring] at lim
  apply lim.congr'
  filter_upwards with s
  rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_add
    (ce.intervalIntegrable 0 s) (ca.intervalIntegrable 0 s)]
  congr 1
  funext x
  unfold excess
  ring

#print axioms projection_limits
#print axioms half_qF
#print axioms half_kF
#print axioms half_power

end LengthGrowth.RotatingFront.Matching.Front
