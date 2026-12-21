import Migration.Carrier.RestartSequence

/-! # The exact length and quadratic energy coefficient survive the restart -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap
open Repeat
variable {v : ℂ} {X Y U V : ℝ → ℂ} {a b c r B : ℝ}
variable {F : ℕ → ℝ → ℝ → ℂ} {R τ : ℕ → ℝ}

structure Selected (F : ℕ → ℝ → ℝ → ℂ) (R τ : ℕ → ℝ) (v : ℂ) (r B a L K : ℝ) : Prop where
  point : ∀ᶠ n in atTop, Restart (F n) (R n) v r B a (tolerance n) (τ n)
  early : Tendsto τ atTop (𝓝 0)
  len : Tendsto (fun n => length (F n (τ n))) atTop (𝓝 L)
  bend : Tendsto (fun n => energy (F n (τ n))/(n:ℝ)^2) atTop (𝓝 K)
  large : Tendsto (fun n => energy (F n (τ n))) atTop atTop
  half : ∀ᶠ n in atTop, energy (F n 0)/2 < energy (F n (τ n))

theorem restart_limits {L K : ℝ} (p : 0 < K) (h : ∀ᶠ n in atTop, Slab (R n) (F n))
    (w : ∀ᶠ n in atTop, Window v r B a (F n 0) (F n (R n)))
    (l : Tendsto (fun n => length (F n 0)) atTop (𝓝 L))
    (e : Tendsto (fun n => energy (F n 0)/(n:ℝ)^2) atTop (𝓝 K)) :
    ∃ τ, Selected F R τ v r B a L K := by
  obtain ⟨t,m⟩ := select_times h w
  obtain ⟨i,j,k⟩ := restart_errors m
  have q : Tendsto (fun n : ℕ => (n:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have b : Tendsto (fun n => energy (F n (t n))/(n:ℝ)^2) atTop (𝓝 K) := by
    simpa only [sub_div,sub_add_cancel,zero_add] using (k.div_atTop q).add e
  refine ⟨t,m,i,?_,b,?_,?_⟩
  · simpa only [sub_add_cancel,zero_add] using j.add l
  · apply (b.pos_mul_atTop p q).congr'
    filter_upwards [eventually_gt_atTop 0] with n u
    exact div_mul_cancel₀ _ (by positivity)
  filter_upwards [(e.div_const 2).eventually_lt b (half_lt_self p),
    eventually_gt_atTop 0] with n z u
  rw [div_right_comm] at z
  exact (div_lt_div_iff_of_pos_right (by positivity : 0 < (n:ℝ)^2)).mp z

end Gap

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.restart_limits
