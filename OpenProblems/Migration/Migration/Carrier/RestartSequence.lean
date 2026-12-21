import Migration.Carrier.InteriorStart

/-! # Select smooth starts separately on each slab with a vanishing absolute error -/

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

def tolerance (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

theorem select_times (h : ∀ᶠ n in atTop, Slab (R n) (F n))
    (w : ∀ᶠ n in atTop, Window v r B a (F n 0) (F n (R n))) :
    ∃ τ : ℕ → ℝ, ∀ᶠ n in atTop, Restart (F n) (R n) v r B a (tolerance n) (τ n) := by
  classical
  let P (n : ℕ) := Slab (R n) (F n) ∧ Window v r B a (F n 0) (F n (R n))
  have t (n : ℕ) (e : P n) : ∃ s, Restart (F n) (R n) v r B a (tolerance n) s :=
    e.1.choose e.2 (by unfold tolerance; positivity)
  refine ⟨fun n => if e : P n then (t n e).choose else 0,?_⟩
  filter_upwards [h,w] with n j k
  have e : P n := ⟨j,k⟩
  rw [dif_pos e]
  exact (t n e).choose_spec

theorem small {f : ℕ → ℝ} (h : ∀ᶠ n in atTop, |f n| < tolerance n) :
    Tendsto f atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero f).mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun _ => abs_nonneg _)
    (h.mono fun _ k => k.le)

theorem restart_errors (d : ∀ᶠ n in atTop, Restart (F n) (R n) v r B a (tolerance n) (τ n)) :
    Tendsto τ atTop (𝓝 0) ∧
    Tendsto (fun n => length (F n (τ n)) - length (F n 0)) atTop (𝓝 0) ∧
    Tendsto (fun n => energy (F n (τ n)) - energy (F n 0)) atTop (𝓝 0) := by
  refine ⟨small ?_,small (d.mono fun _ j => j.length),small (d.mono fun _ j => j.energy)⟩
  filter_upwards [d] with n j
  rw [abs_of_pos j.time.1]
  exact j.early

end Gap

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.select_times
#print axioms MigrationGeometry.Carrier.Gap.restart_errors
