import Migration.Carrier.Center.ReciprocalWeights

/-! # Central forcing is bounded after rescaling and the inverse restores all weighted moments -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Center
open Frequency Evolution LongPeriod
variable {N R m i r l q : ℤ} {j k : ℕ} {η : ℝ}
variable {E : Type*} [NormedAddCommGroup E] {f : ℤ → E} {x : ℤ → ℤ → E}
variable [NormedSpace ℂ E]

theorem taper_sum (s : Mixed wt 0 wt j x) (R : ℤ) (k : ℕ) :
    Mixed (weight R) k wt j (scale (taper R k) x) ∧
    mixedNorm (weight R) k wt j (scale (taper R k) x) = mixedNorm wt 0 wt j x := by
  have a (m) := order_scale _ (taper_pos R k m).le (s.row m)
  have e : (fun m => weight R m ^ k * orderNorm wt j (scale (taper R k) x m)) =
      (fun m => wt m ^ 0 * orderNorm wt j (x m)) := by
    funext m
    rw [scale,(a m).2,← mul_assoc,pay_cancel,pow_zero]
  refine ⟨⟨fun m => (a m).1,e.symm ▸ s.total⟩,?_⟩
  exact congrArg (fun f : ℤ → ℝ => ∑' m, f m) e

theorem rescale_input (v : Scales N R η) (s : OrderSum (weight N) j f) (k : ℕ) :
    Mixed wt 0 wt j (scale (power R k) (low η N f)) ∧
    mixedNorm wt 0 wt j (scale (power R k) (low η N f)) ≤
      2^k * 2^j * orderNorm (weight N) j f := by
  obtain ⟨a,u⟩ := low_norm v.period v.small s
  have l (m) (t : OrderSum wt j (low η N f m)) :
      OrderSum wt j (scale (power R k) (low η N f) m) ∧
      orderNorm wt j (scale (power R k) (low η N f) m) ≤
        2^k * orderNorm wt j (low η N f m) := by
    obtain ⟨w,d⟩ := order_scale _ (power_pos R k m).le t
    refine ⟨w,?_⟩
    rw [scale,d]
    by_cases b : |waveNo N m| < η
    · exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (weight_pos _ _).le (v.input b) k)
        (norm_nn (fun i => (wt_pos i).le) _ _)
    have z : low η N f m = 0 := funext fun _ => if_neg b
    rw [z,(order_zero ..).2,mul_zero,mul_zero]
  obtain ⟨t,b⟩ := a.bound (fun i => (wt_pos i).le) (fun i => (wt_pos i).le) l
  rw [mul_assoc]
  exact ⟨t,b.trans (mul_le_mul_of_nonneg_left u (by positivity))⟩

end Center

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Center.rescale_input
#print axioms MigrationGeometry.Carrier.Center.taper_sum
