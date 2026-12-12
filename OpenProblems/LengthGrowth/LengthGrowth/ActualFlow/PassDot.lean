import LengthGrowth.ActualFlow.PassBackground
import LengthGrowth.ActualFlow.PassWeak
import LengthGrowth.ActualFlow.PassScale
import LengthGrowth.ActualFlow.ReadDot

/-! The time derivative on the fixed interval has locally finite energy.
Only the pullback of the original weak time derivative is potentially
discontinuous. The transport and cut profile terms are jointly continuous. -/

noncomputable section
open MeasureTheory Set
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000

private theorem unit_square_cont {v : ℝ → ℝ → ℝ} (hv : Continuous (Function.uncurry v)) :
    Continuous (fun t => (endNorm 1 (v t))^2) := by
  have h₂ : Continuous (Function.uncurry (fun t z => (v t z)^2)) := by
    change Continuous (fun p : ℝ × ℝ => (Function.uncurry v p)^2)
    fun_prop
  have h : Continuous (fun t => ∫ z in (0:ℝ)..1, (v t z)^2) :=
    (moving_integral (f := fun t z => (v t z)^2) h₂).comp
      (continuous_id'.prodMk continuous_const)
  apply h.congr
  intro t
  rw [endNorm,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    intervalIntegral.integral_of_le zero_le_one]

namespace ReadFamily

variable {a : Profile} {R D η K M N J ρ F T : ℝ}
variable (S : ReadFamily a R D η K M N J ρ F T) {g : Forcing}

def unitDot (g : Forcing) : ℝ → ℝ → ℝ :=
  fixedDot R a.w (S.init.P.pathJet g) (S.q g) + S.bgRate g

private def shiftField (g : Forcing) (t z : ℝ) : ℝ :=
  a.w*z*S.init.P.pathJet g t 1 (lengthAt R a.w t*z) + S.bgRate g t z

private theorem shiftField_cont (hg : readBall a R D η K M N J ρ g) :
    Continuous (Function.uncurry (S.shiftField g)) := by
  have hs : Continuous (fun p : ℝ × ℝ => (p.1,lengthAt R a.w p.1*p.2)) :=
    continuous_fst.prodMk (((length_cont R a.w).comp continuous_fst).mul continuous_snd)
  exact (((continuous_const (y := a.w)).mul continuous_snd).mul
    ((S.spatial g).c₁.comp hs)).add (S.bgRate_cont hg)

private theorem dot_split (g : Forcing) :
    S.unitDot g = (fun t z => S.q g t (lengthAt R a.w t*z)) + S.shiftField g := by
  funext t z
  exact add_assoc _ _ _

theorem unitDot_meas (hg : readBall a R D η K M N J ρ g) :
    Measurable (Function.uncurry (S.unitDot g)) := by
  have hs : Continuous (fun p : ℝ × ℝ => (p.1,lengthAt R a.w p.1*p.2)) :=
    continuous_fst.prodMk (((length_cont R a.w).comp continuous_fst).mul continuous_snd)
  rw [S.dot_split g]
  exact ((S.spatial g).time.comp hs.measurable).add (S.shiftField_cont hg).measurable

theorem unitDot_mem (hg : readBall a R D η K M N J ρ g) (t : ℝ) :
    MemLp (S.unitDot g t) 2 (endMeasure 1) := by
  have hL : 1 ≤ lengthAt R a.w t := le_trans (by norm_num) (S.domain.ready.long t)
  rw [S.dot_split g]
  exact (pass_scale_mem hL ((S.spatial g).mem t)).add
    (read_mem ((S.shiftField_cont hg).uncurry_left t) 1)

theorem unitDot_local (hg : readBall a R D η K M N J ρ g) (T' : ℝ) (ht : 0 < T') :
    IntegrableOn (fun t => (endNorm 1 (S.unitDot g t))^2) (Ioc (0:ℝ) T') := by
  have hv := S.shiftField_cont hg
  have hi : Integrable (fun t => (endNorm 1 (S.shiftField g t))^2) (endMeasure T') :=
    ((unit_square_cont hv).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hj : Integrable (fun t => (endNorm (lengthAt R a.w t) (S.q g t))^2)
      (endMeasure T') := S.dot_local g T' ht
  have hm := endNorm_meas (L := fun _ => 1) measurable_const (S.unitDot_meas hg)
  apply ((hj.add hi).const_mul (2 : ℝ)).mono' (hm.pow_const 2).aestronglyMeasurable
  filter_upwards with t
  have hL : 1 ≤ lengthAt R a.w t := le_trans (by norm_num) (S.domain.ready.long t)
  have hb : endNorm 1 (S.unitDot g t) ≤
      endNorm (lengthAt R a.w t) (S.q g t) + endNorm 1 (S.shiftField g t) := by
    rw [S.dot_split g]
    exact (end_norm_add (pass_scale_mem hL ((S.spatial g).mem t))
      (read_mem (hv.uncurry_left t) 1)).trans (add_le_add (pass_scale_norm hL _) le_rfl)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ (endNorm_nonneg _ _) hb 2).trans ?_
  simp only [Pi.add_apply]
  linarith only [sq_nonneg (endNorm (lengthAt R a.w t) (S.q g t) - endNorm 1 (S.shiftField g t))]

#print axioms unitDot_meas
#print axioms unitDot_mem
#print axioms unitDot_local

end ReadFamily
end LengthGrowth.RotatingFront.Rows.Join
