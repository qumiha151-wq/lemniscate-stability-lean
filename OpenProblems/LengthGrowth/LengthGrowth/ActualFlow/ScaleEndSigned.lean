import LengthGrowth.ActualFlow.ScaleEndIntegral

/-! Signed endpoint differences and the corresponding estimate on the velocity. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 800000

variable {L m D : ℝ} {k p u v w z : ℝ → ℝ}

private theorem signed_bound {f g : ℝ → ℝ} {B : ℝ} (hL : 0 ≤ L)
    (hf : Integrable f (endMeasure L))
    (h : Integrable (fun x => f x - g x) (endMeasure L) ∧
      (∫ x in Ioc (0:ℝ) L, |f x - g x|) ≤ B) :
    |(∫ x in (0:ℝ)..L, f x) - (∫ x in (0:ℝ)..L, g x)| ≤ B := by
  have hg : Integrable g (endMeasure L) := by
    have h' : Integrable (f - (f - g)) (endMeasure L) := hf.sub h.1
    rwa [sub_sub_cancel] at h'
  rw [intervalIntegral.integral_of_le hL, intervalIntegral.integral_of_le hL,
    ← integral_sub hf hg]
  exact abs_integral_le_integral_abs.trans h.2

theorem endpointRest_diff (hL : 0 ≤ L) (hm : 1/2 ≤ m) (hm' : m ≤ 3/2) (hD : 0 ≤ D)
    (hk : AEStronglyMeasurable k (endMeasure L))
    (hu : MemLp u 2 (endMeasure L)) (hw : MemLp w 2 (endMeasure L))
    (hv : MemLp v 2 (endMeasure L)) (hz : MemLp z 2 (endMeasure L))
    (hb : ∀ᵐ x ∂endMeasure L, |k x| ≤ D ∧ |u x| ≤ 1 ∧ |w x| ≤ 1) :
    |(∫ x in (0:ℝ)..L, endpointRest m (k x) (u x) (v x)) -
      (∫ x in (0:ℝ)..L, endpointRest m (k x) (w x) (z x))| ≤ endCoeff D *
      ((endNorm L u + endNorm L w + endNorm L v + endNorm L z) *
        (endNorm L (u-w) + endNorm L (v-z))) := by
  refine signed_bound hL ?_ (endpointRest_integral hm hm' hD hk hu hw hv hz hb)
  have hi := (endpointRest_integral hm hm' hD hk hu (memLp_const 0) hv (memLp_const 0)
    (hb.mono fun _ h => ⟨h.1, h.2.1, by norm_num⟩)).1
  simpa [endpointRest] using hi

theorem endpointTerm_diff (hL : 0 ≤ L) (hm : 1/2 ≤ m) (hm' : m ≤ 3/2) (hD : 0 ≤ D)
    (hk : AEStronglyMeasurable k (endMeasure L)) (hp : AEStronglyMeasurable p (endMeasure L))
    (hu : MemLp u 2 (endMeasure L)) (hw : MemLp w 2 (endMeasure L))
    (hv : MemLp v 2 (endMeasure L)) (hz : MemLp z 2 (endMeasure L))
    (hb : ∀ᵐ x ∂endMeasure L, |k x| ≤ D ∧ |p x| ≤ D ∧ |u x| ≤ 1 ∧ |w x| ≤ 1) :
    |(∫ x in (0:ℝ)..L, endpointTerm m (k x) (p x) (u x) (v x)) -
      (∫ x in (0:ℝ)..L, endpointTerm m (k x) (p x) (w x) (z x))| ≤ endCoeff D *
      ((Real.sqrt L + endNorm L v + endNorm L z) *
        (endNorm L (u-w) + endNorm L (v-z))) := by
  refine signed_bound hL ?_ (endpointTerm_integral hL hm hm' hD hk hp hu hw hv hz hb)
  have hi := (endpointTerm_integral hL hm hm' hD hk hp hu (memLp_const 0) hv (memLp_const 0)
    (hb.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, by norm_num⟩)).1
  simpa [endpointTerm] using hi

theorem velocity_endpoint_diff (a : Profile) (hL : 0 ≤ L) (hm : 1/2 ≤ m) (hm' : m ≤ 3/2)
    (hsize : 1 ≤ m*L) (hD : 0 ≤ D)
    (cu : ContinuousOn u (Icc 0 L)) (cw : ContinuousOn w (Icc 0 L))
    (hv : MemLp v 2 (endMeasure L)) (hz : MemLp z 2 (endMeasure L))
    (du : ∀ᵐ x ∂endMeasure L, HasDerivAt u (v x) x)
    (dw : ∀ᵐ x ∂endMeasure L, HasDerivAt w (z x) x)
    (eu : HasDerivAt u 0 L) (ew : HasDerivAt w 0 L)
    (hb : ∀ᵐ x ∂endMeasure L, |truncated a (m*L) (m*x)| ≤ D ∧
      |deriv (truncated a (m*L)) (m*x)| ≤ D ∧ |u x| ≤ 1 ∧ |w x| ≤ 1) :
    let K := truncated a (m*L)
    |Quarter.G (K + fun y => u (y/m)) (m*L) -
      Quarter.G (K + fun y => w (y/m)) (m*L)| ≤ endCoeff D *
      ((Real.sqrt L + endNorm L v + endNorm L z) *
        (endNorm L (u-w) + endNorm L (v-z))) := by
  have hm₀ : 0 < m := by linarith
  have hK : ContDiff ℝ 1 (truncated a (m*L)) := (truncated_smooth a (m*L)).of_le (by simp)
  have ck := hK.continuous.comp (continuous_const.mul continuous_id' : Continuous (fun x => m*x))
  have cp := (contDiff_one_iff_deriv.mp hK).2.comp
    (continuous_const.mul continuous_id' : Continuous (fun x => m*x))
  have hu : MemLp u 2 (endMeasure L) :=
    (memLp_two_iff_integrable_sq ((cu.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).mpr
      (((cu.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
  have hw : MemLp w 2 (endMeasure L) :=
    (memLp_two_iff_integrable_sq ((cw.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).mpr
      (((cw.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
  have hi := endpointTerm_diff hL hm hm' hD ck.aestronglyMeasurable cp.aestronglyMeasurable hu hw hv hz hb
  rw [← uIcc_of_le hL] at cu cw
  unfold endMeasure at hv hz du dw
  rw [← uIoc_of_le hL] at hv hz du dw
  dsimp only
  rw [velocity_endpoint_weak a hm₀ hsize cu hv du eu,
    velocity_endpoint_weak a hm₀ hsize cw hz dw ew, add_sub_add_left_eq_sub]
  exact hi

#print axioms endpointRest_diff
#print axioms endpointTerm_diff
#print axioms velocity_endpoint_diff

end LengthGrowth.RotatingFront.Rows.Join
