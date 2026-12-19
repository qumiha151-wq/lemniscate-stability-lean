import SolitonClassification.Limits.InflectionMoments
import SolitonClassification.Limits.MinimumBending

/-! # The central stress envelope carries at least one inflection unit -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem Trace.peak_frequency {Y W : ℝ → ℂ} (a : Trace Y W) :
    kappaStar ≤ frequency W (-halfTime) halfTime := by
  rw [frequency,←kappa_value]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (Real.sqrt_nonneg _) cycle_pos.le)
  have p := half_pos
  have b := intervalIntegral.integral_comp_mul_add (radius W)
    (a:=(-1:ℝ)) (b:=1) p.ne' 0
  rw [mul_neg_one,mul_one,add_zero,add_zero,smul_eq_mul] at b
  have d := intervalIntegral.integral_mono_on (μ:=volume) (f:=fun x : ℝ => √(1-x^2))
    (g:=fun x => radius W (halfTime*x+0)) (by norm_num : (-1:ℝ)≤1)
    ((show Continuous (fun x : ℝ => √(1-x^2)) by fun_prop).intervalIntegrable _ _)
    ((a.wc.norm.sqrt.comp (by fun_prop : Continuous (fun x : ℝ => halfTime*x+0))).intervalIntegrable _ _)
    (fun x _ => Real.sqrt_le_sqrt (by
      have e := a.envelope (halfTime*x+0)
      rw [add_zero,←mul_assoc,halfTime,mul_div_cancel₀ _ omega0_pos.ne',one_mul] at e
      simpa only [add_zero,halfTime] using e))
  rw [integral_sqrt_one_sub_sq,b,←div_eq_inv_mul,le_div_iff₀ p] at d
  exact le_trans (le_of_eq (show π/(2*omega0)=π/2*halfTime by unfold halfTime;ring)) d

namespace Profile
variable (p : Profile)

def periodInflections := p.inflections 0 p.length

theorem second_half (L : ℝ) (h : Function.Periodic p.slow.w L) :
    p.arcFrequency 0 halfTime+p.arcFrequency (-halfTime+L) L =
      p.arcFrequency (-halfTime) halfTime := by
  have v := intervalIntegral.integral_comp_add_right (fun x => √(p.slow.w x))
    (a:=-halfTime) (b:=0) L
  simp only [h _,zero_add] at v
  rw [p.frequency_eq,p.frequency_eq,p.frequency_eq,←v,←mul_add,add_comm
    (∫ x in (0:ℝ)..halfTime, √(p.slow.w x)),
    intervalIntegral.integral_add_adjacent_intervals
      (p.slow.w_c.sqrt.intervalIntegrable _ _) (p.slow.w_c.sqrt.intervalIntegrable _ _)]

theorem pair_bound {Z : Set ℝ} {L : ℝ} (l : 2*halfTime≤L)
    (f : (p.zerosOn 0 L Z).Finite) :
    p.normalizedCount 0 halfTime Z+p.normalizedCount (-halfTime+L) L Z≤
      p.normalizedCount 0 L Z := by
  have m := half_pos
  have q : p.arcAt halfTime≤p.arcAt (-halfTime+L) :=
    p.arcAt_strict.monotone (by linarith)
  have k := p.arcAt_strict.monotone m.le
  have b : p.zerosOn 0 halfTime Z ∪ p.zerosOn (-halfTime+L) L Z ⊆ p.zerosOn 0 L Z := by
    rintro x (i|i)
    · exact ⟨⟨i.1.1,i.1.2.trans_le (p.arcAt_strict.monotone (by linarith))⟩,i.2⟩
    exact ⟨⟨(k.trans q).trans i.1.1,i.1.2⟩,i.2⟩
  have u : Disjoint (p.zerosOn 0 halfTime Z) (p.zerosOn (-halfTime+L) L Z) :=
    disjoint_left.mpr fun _ i j => i.1.2.not_ge (q.trans j.1.1)
  have w := ncard_le_ncard b f
  rw [ncard_union_eq u (f.subset (union_subset_iff.mp b).1)
    (f.subset (union_subset_iff.mp b).2)] at w
  rw [normalizedCount,normalizedCount,normalizedCount,←add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast w) p.Hp.le

end Profile

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Trace.peak_frequency
#print axioms ClosedSimilarity.Limits.Profile.pair_bound
