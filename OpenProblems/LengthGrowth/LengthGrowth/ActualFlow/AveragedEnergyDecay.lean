import LengthGrowth.ActualFlow.ForcePersistence
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! Energy decay from a uniform bound on the bending energy weighted by a
power of the averaging radius. The radius is specified by its actual
arclength integral, with the variable changed to the unit kernel scale. -/

noncomputable section
open Set MeasureTheory
namespace LengthGrowth.AveragedEnergy

def kernel (z : ℝ) : ℝ := (1 + ‖z‖) ^ (-(20:ℝ))

theorem kernel_integrable : Integrable kernel := by
  exact integrable_one_add_norm (by simp)

def kernelBound : ℝ := 1 + ∫ z, kernel z

theorem kernel_nonneg (z : ℝ) : 0 ≤ kernel z := by
  unfold kernel
  positivity

theorem kernelBound_pos : 0 < kernelBound :=
  add_pos_of_pos_of_nonneg one_pos (integral_nonneg kernel_nonneg)

def normalizedRadius (c : ClosedFrenetCurve) (a : ℝ → ℝ) : Prop :=
  Continuous a ∧ ∀ s ∈ Icc 0 c.period, 0 < a s ∧
    (a s)^2 * (∫ z, kernel z * (c.curvature (s - a s * z)^2 / 2)) = 1

def weightedEnergy (c : ClosedFrenetCurve) (a : ℝ → ℝ) (β : ℝ) : ℝ :=
  (∫ s in 0..c.period, c.curvature s ^ 2 * a s ^ β) / 2

theorem radius_lower {c : ClosedFrenetCurve} {a : ℝ → ℝ} (ha : normalizedRadius c a)
    {H : ℝ} (hp : 0 < H) (cap : ∀ u, c.curvature u ^ 2 / 2 ≤ H)
    {s : ℝ} (hs : s ∈ Icc 0 c.period) :
    1 ≤ kernelBound * H * (a s)^2 := by
  have h := integral_mono_of_nonneg (μ := volume)
    (f := fun z => kernel z * (c.curvature (s - a s * z)^2 / 2))
    (Filter.Eventually.of_forall (fun z => mul_nonneg (kernel_nonneg z) (by positivity)))
    (kernel_integrable.mul_const H)
    (Filter.Eventually.of_forall (fun z => mul_le_mul_of_nonneg_left (cap _) (kernel_nonneg z)))
  rw [integral_mul_const] at h
  have b : (∫ z, kernel z) ≤ kernelBound := le_add_of_nonneg_left zero_le_one
  exact (ha.2 s hs).2.ge.trans (by
    rw [mul_comm (kernelBound * H)]
    exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right b hp.le)) (sq_nonneg _))

/-- A pointwise cubic estimate for the bending density, valid along the
entire periodic lift. -/
theorem density_cube (c : ClosedFrenetCurve) (s : ℝ) :
    (c.curvature s ^ 2 / 2)^3 ≤ 2097152 * (c.energy * c.dissipation) := by
  have h := c.energy_dissipation_controls_curvature s
  rw [Even.pow_abs (show Even 6 by decide)] at h
  linarith only [h]

theorem weighted_comparison {c : ClosedFrenetCurve} {a : ℝ → ℝ} {β H : ℝ}
    (ha : normalizedRadius c a) (hb : 0 < β) (hp : 0 < H)
    (cap : ∀ u, c.curvature u ^ 2 / 2 ≤ H) :
    c.energy ≤ (kernelBound * H) ^ (β/2) * weightedEnergy c a β := by
  let C := (kernelBound * H) ^ (β/2)
  have kb := kernelBound_pos
  have bound (s : ℝ) (hs : s ∈ Icc 0 c.period) :
      c.curvature s ^ 2 ≤ C * (c.curvature s ^ 2 * a s ^ β) := by
    have ap := (ha.2 s hs).1
    have p := Real.rpow_le_rpow zero_le_one (radius_lower ha hp cap hs)
      (show 0 ≤ β/2 by positivity)
    rw [Real.one_rpow, Real.mul_rpow (by positivity) (sq_nonneg _),
      ← Real.rpow_natCast_mul ap.le] at p
    norm_num at p
    rw [show 2 * (β / 2) = β by ring] at p
    calc
      _ = c.curvature s ^ 2 * 1 := (mul_one _).symm
      _ ≤ c.curvature s ^ 2 * (C * a s ^ β) :=
        mul_le_mul_of_nonneg_left p (sq_nonneg _)
      _ = _ := by ring
  have cont := c.curvature_continuous.pow 2
  have ca : Continuous (fun s => a s ^ β) := ha.1.rpow_const (fun _ => Or.inr hb.le)
  have h := intervalIntegral.integral_mono_on (μ := volume) c.period_pos.le
    (cont.intervalIntegrable _ _) (((cont.mul ca).const_mul C).intervalIntegrable _ _) bound
  rw [intervalIntegral.integral_const_mul] at h
  unfold ClosedFrenetCurve.energy weightedEnergy
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (by norm_num)

theorem inverse_power_slope {E D K β : ℝ} (ep : 0 < E) (dp : 0 < D)
    (kp : 0 < K) (hb : 0 < β) (cap : E ≤ K * (E * D) ^ (β/6)) :
    1 ≤ K ^ (6/β) * (D * E ^ (1 - 6/β)) := by
  have p := Real.rpow_le_rpow ep.le cap (show 0 ≤ 6/β by positivity)
  rw [Real.mul_rpow kp.le (by positivity), ← Real.rpow_mul (mul_pos ep dp).le,
    show β/6 * (6/β) = 1 by field_simp, Real.rpow_one] at p
  have s := mul_le_mul_of_nonneg_right p (Real.rpow_nonneg ep.le (-(6/β)))
  rw [← Real.rpow_add ep, add_neg_cancel, Real.rpow_zero] at s
  rw [sub_eq_add_neg, Real.rpow_add ep, Real.rpow_one]
  exact s.trans_eq (by ring)

/-- Comparison on the full nonnegative time axis. No derivative at the
initial time is required. -/
theorem decay_of_comparison {E D : ℝ → ℝ} {K β : ℝ}
    (kp : 0 < K) (hb : 0 < β) (small : β < 3)
    (ep : ∀ t, 0 ≤ t → 0 < E t) (dp : ∀ t, 0 ≤ t → 0 < D t)
    (ce : ContinuousOn E (Ici 0)) (law : ∀ t, 0 < t → HasDerivAt E (-D t) t)
    (cap : ∀ t, 0 ≤ t → E t ≤ K * (E t * D t) ^ (β/6)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → E t ≤ C * (1+t)^(-β/(6-2*β)) := by
  let q := 6/β - 2
  have qp : 0 < q := sub_pos.mpr ((lt_div_iff₀ hb).mpr (by linarith))
  let m := min (E 0 ^ (-q)) (q / K ^ (6/β))
  have mp : 0 < m := lt_min (Real.rpow_pos_of_pos (ep _ le_rfl) _) (by positivity)
  let f := fun t => E t ^ (-q) - m * t
  have df (t : ℝ) (ht : 0 < t) : HasDerivAt f
      ((-D t) * (-q) * E t ^ (-q-1) - m) t := by
    exact (((law t ht).rpow_const (p := -q)
      (Or.inl (ep t ht.le).ne')).sub ((hasDerivAt_id' t).const_mul m)).congr_deriv
      (by rw [mul_one])
  have mono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact (ce.rpow_const (fun t ht => Or.inl (ep t ht).ne')).sub
        (continuousOn_const.mul continuousOn_id)
    · intro t ht
      rw [interior_Ici] at ht
      exact (df t ht).differentiableAt.differentiableWithinAt
    intro t ht
    rw [interior_Ici] at ht
    have tp : 0 < t := ht
    have p := inverse_power_slope (ep t tp.le) (dp t tp.le) kp hb (cap t tp.le)
    rw [(df t tp).deriv, show -q-1 = 1-6/β by dsimp [q]; ring]
    apply sub_nonneg.mpr
    refine (min_le_right _ _).trans ((div_le_iff₀ (by positivity)).mpr ?_)
    exact (show q ≤ _ from (mul_one q).ge.trans
      (mul_le_mul_of_nonneg_left p qp.le)).trans_eq (by ring)
  refine ⟨m ^ (-1/q), Real.rpow_pos_of_pos mp _, ?_⟩
  intro t ht
  have ord := mono (mem_Ici.mpr (le_refl (0:ℝ))) (mem_Ici.mpr ht) ht
  have b : m * (1+t) ≤ E t ^ (-q) := by
    dsimp only [f] at ord
    have b0 : m ≤ E 0 ^ (-q) := min_le_left _ _
    linarith only [ord,b0]
  have d := Real.rpow_le_rpow_of_nonpos (by positivity) b
    (show -1/q ≤ 0 by exact div_nonpos_of_nonpos_of_nonneg (by norm_num) qp.le)
  rw [← Real.rpow_mul (ep t ht).le, show -q * (-1/q) = 1 by field_simp, Real.rpow_one,
      Real.mul_rpow mp.le (by positivity)] at d
  have exp : -1/q = -β/(6-2*β) := by
    have nz : 6-2*β ≠ 0 := by linarith
    rw [div_eq_div_iff qp.ne' nz]
    unfold q
    field_simp
  rwa [exp] at d ⊢

end LengthGrowth.AveragedEnergy

namespace LengthGrowth.ActualFlow.ForwardImmersion
open LengthGrowth.AveragedEnergy

/-- A uniform bound on the weighted bending integral gives the power decay
of the ordinary bending energy. The cubic stress estimate and the energy
identity are applied to the actual immersed curve at every time. -/
theorem decay_from_averaged_bending (c : ForwardImmersion) (flow : c.IsNormalFEF)
    {β M : ℝ} (hb : 0 < β) (small : β < 3) (mp : 0 < M)
    (bounds : ∀ t : ℝ, ∀ ht : 0 ≤ t,
      ∃ a : ℝ → ℝ, normalizedRadius (c.regularPositionAt ht).closedFrenetCurve a ∧
        weightedEnergy (c.regularPositionAt ht).closedFrenetCurve a β ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → c.energy t ≤ C * (1+t)^(-β/(6-2*β)) := by
  let K := kernelBound ^ (β/2) * (2097152:ℝ) ^ (β/6) * M
  have kb := kernelBound_pos
  apply decay_of_comparison (D := c.dissipation) (K := K) (β := β)
    (by dsimp [K]; positivity) hb small (fun _ ht => c.energy_pos ht)
    (fun _ ht => c.force_dissipation_pos ht) c.energy_continuousOn
    (fun _ ht => c.energy_hasDerivAt_normal flow ht)
  intro t ht
  obtain ⟨a,ha,budget⟩ := bounds t ht
  let p := c.regularPositionAt ht
  let γ := p.closedFrenetCurve
  have ep : 0 < c.energy t := c.energy_pos ht
  have dp : 0 < c.dissipation t := c.force_dissipation_pos ht
  let H := (2097152 * (c.energy t * c.dissipation t)) ^ (1/3:ℝ)
  have hp : 0 < H := by dsimp [H]; positivity
  have h3 : H^3 = 2097152 * (c.energy t * c.dissipation t) := by
    unfold H
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have cap (u : ℝ) : γ.curvature u ^ 2 / 2 ≤ H := by
    apply (pow_le_pow_iff_left₀ (by positivity) hp.le (by norm_num : (3:ℕ) ≠ 0)).mp
    have h := density_cube p.closedFrenetCurve u
    rw [p.closedFrenetCurve_energy, p.closedFrenetCurve_dissipation] at h
    rw [h3]
    exact h
  have h := (weighted_comparison ha hb hp cap).trans
    (mul_le_mul_of_nonneg_left budget (by positivity))
  rw [p.closedFrenetCurve_energy] at h
  refine h.trans_eq ?_
  rw [Real.mul_rpow kb.le hp.le]
  unfold H K
  rw [← Real.rpow_mul (by positivity), show (1:ℝ)/3 * (β/2) = β/6 by ring,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2097152) (mul_pos ep dp).le]
  ring

end LengthGrowth.ActualFlow.ForwardImmersion
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.decay_from_averaged_bending
