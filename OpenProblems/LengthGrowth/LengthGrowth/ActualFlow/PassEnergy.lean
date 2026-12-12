import LengthGrowth.ActualFlow.PassEnergyBase
import LengthGrowth.ActualFlow.ReadEnergy
import LengthGrowth.ActualFlow.ScaleIntegral

/-! The spatial derivatives on the fixed interval have finite energy
on every compact time interval. The powers of the reference length
are kept inside the time integral. -/

noncomputable section
open MeasureTheory Set Filter
namespace LengthGrowth.RotatingFront.Rows.Join.ReadFamily
set_option maxHeartbeats 750000

variable {a : Profile} {R D η K M N J ρ F T : ℝ}
variable (S : ReadFamily a R D η K M N J ρ F T) {g : Forcing}

theorem unitBase_square_cont (hg : readBall a R D η K M N J ρ g) (i : Fin 5) :
    Continuous (fun t => (endNorm 1 (S.unitBase g i t))^2) := by
  have h₂ : Continuous (Function.uncurry (fun t z => (S.unitBase g i t z)^2)) :=
    (S.unitBase_cont hg i).pow 2
  have h : Continuous (fun t => ∫ z in (0:ℝ)..1, (S.unitBase g i t z)^2) :=
    (moving_integral (f := fun t z => (S.unitBase g i t z)^2) h₂).comp
      (continuous_id'.prodMk continuous_const)
  apply h.congr
  intro t
  rw [endNorm,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    intervalIntegral.integral_of_le zero_le_one]

theorem unitJet_bound (hg : readBall a R D η K M N J ρ g) (i : Fin 5)
    {t : ℝ} (ht : 0 ≤ t) :
    endNorm 1 (S.unitJet g t i) ≤ endNorm 1 (S.unitBase g i t) +
      (lengthAt R a.w t)^i.val * (Real.exp (η*t) *
        endNorm (lengthAt R a.w t) (S.init.P.pathJet g t i)) := by
  let L := lengthAt R a.w t
  have hL : 1 ≤ L := S.domain.long.trans (length_min S.domain.ready.speed.le R t)
  have he : 1 ≤ Real.exp (η*t) := Real.one_le_exp_iff.mpr (mul_nonneg S.domain.weight.le ht)
  have hv := pass_scale_mem hL (S.referenceJet_mem g i t)
  have hc := read_mem ((S.unitBase_cont hg i).uncurry_left t) 1
  refine (end_norm_add hc (hv.const_mul (L^i.val))).trans (add_le_add le_rfl ?_)
  have hp : 0 ≤ L^i.val := by positivity
  rw [read_scale _ hp]
  exact mul_le_mul_of_nonneg_left ((pass_scale_norm hL _).trans
    (le_mul_of_one_le_left (endNorm_nonneg _ _) he)) hp

theorem unitJet_local (hg : readBall a R D η K M N J ρ g) (i : Fin 5)
    (T' : ℝ) (ht : 0 < T') :
    IntegrableOn (fun t => (endNorm 1 (S.unitJet g t i))^2) (Ioc (0:ℝ) T') := by
  let F (t : ℝ) := Real.exp (η*t) * endNorm (lengthAt R a.w t) (S.init.P.pathJet g t i)
  let C (t : ℝ) := (lengthAt R a.w t)^i.val
  have hc : Continuous C := (length_cont R a.w).pow i.val
  have hf : Integrable (fun t => (F t)^2) half :=
    (S.init.P.pathJet_energy (S.domain.bounds S.init.modes) g (S.domain.small hg) i).1
  have hμ : endMeasure T' ≤ half :=
    Measure.restrict_mono (fun _ hx => hx.1) le_rfl
  have hi : IntervalIntegrable (fun t => (F t)^2) volume 0 T' :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr (hf.mono_measure hμ)
  have hj : Integrable (fun t => (C t)^2 * (F t)^2) (endMeasure T') :=
    (hi.continuousOn_mul (hc.pow 2).continuousOn).1
  have hb : Integrable (fun t => (endNorm 1 (S.unitBase g i t))^2) (endMeasure T') :=
    ((S.unitBase_square_cont hg i).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hm := endNorm_meas (L := fun _ => 1) (u := fun t => S.unitJet g t i)
    measurable_const (S.unitJet_meas hg i)
  apply ((hb.add hj).const_mul (2:ℝ)).mono' (hm.pow_const 2).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hd : endNorm 1 (S.unitJet g t i) ≤ endNorm 1 (S.unitBase g i t) + C t * F t :=
    S.unitJet_bound hg i hx.1.le
  refine (pow_le_pow_left₀ (endNorm_nonneg _ _) hd 2).trans ?_
  simp only [Pi.add_apply]
  linarith only [sq_nonneg (endNorm 1 (S.unitBase g i t) - C t * F t)]

end LengthGrowth.RotatingFront.Rows.Join.ReadFamily

#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.unitBase_square_cont
#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.unitJet_bound
#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.unitJet_local
