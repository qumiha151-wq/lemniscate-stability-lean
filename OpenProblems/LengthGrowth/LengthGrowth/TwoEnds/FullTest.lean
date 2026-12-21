import LengthGrowth.TwoEnds.MovingTest
import LengthGrowth.ActualFlow.ModeLimit

/-! # Removing the spatial cutoff from weak tests with a local integral bound -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}

namespace Weak
variable {f g p q : ℝ → ℝ → ℝ}

variable {φ ψ : ℝ → ℝ}

def vanish (f : ℝ → ℝ → ℝ) :=
  ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo 0 1 →
    let F := fun t => ∫ s in Ioc (0:ℝ) 1, ψ s * f t s
    Integrable F half ∧ (∫ t, F t ∂half) = 0

theorem vanish.limit (h : vanish f) (k : Local f) {T : ℝ}
    (off : ∀ t, T < t → ∀ s, f t s = 0) :
    Integrable (fun t => ∫ s in Ioc (0:ℝ) 1, f t s) half ∧
      (∫ t, (∫ s in Ioc (0:ℝ) 1, f t s) ∂half) = 0 := by
  let χ := fun n => modeCut n (fun _ => (1:ℝ))
  let F := fun n t => ∫ s in Ioc (0:ℝ) 1, χ n s * f t s
  have he (n : ℕ) : Integrable (F n) half ∧ (∫ t, F n t ∂half) = 0 :=
    h _ (modeCut_smooth n contDiff_const) (modeCut_support n _)
  have b (n : ℕ) (t s : ℝ) : ‖χ n s * f t s‖ ≤ |f t s| := by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (modeCut_unit n (fun _ => abs_one.le) s)
  have j (t : ℝ) : Tendsto (fun n => F n t) atTop (𝓝 (∫ s in Ioc (0:ℝ) 1, f t s)) := by
    have m (n : ℕ) : AEStronglyMeasurable (fun s => χ n s*f t s) (endMeasure 1) :=
      (modeCut_smooth n contDiff_const).continuous.aestronglyMeasurable.mul (k.slice t).1
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall m)
      (Eventually.of_forall fun n => Eventually.of_forall (b n t)) (k.slice t).abs ?_
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    simpa only [one_mul] using (modeCut_lim (fun _ => (1:ℝ)) hs).mul
      (tendsto_const_nhds (x := f t s) (f := atTop))
  obtain ⟨H,hi,hb⟩ := k.bound T
  let B := (Ioc (0:ℝ) T).indicator H
  have i : Integrable B half :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr hi).mono_measure
      (Measure.restrict_le_self (s := Ioi (0:ℝ)) (μ := volume))
  have r (t : ℝ) (ht : 0 < t) : mass (f t) ≤ B t := by
    by_cases v : t ≤ T
    · rw [show B t = H t from indicator_of_mem (show t ∈ Ioc (0:ℝ) T from ⟨ht,v⟩) H]
      exact hb t ⟨ht,v⟩
    rw [show B t = 0 from indicator_of_notMem (show t ∉ Ioc (0:ℝ) T from fun m => v m.2) _]
    simp [mass,off t (not_le.mp v)]
  have p : ∀ᶠ n in atTop, ∀ᵐ t ∂half, ‖F n t‖ ≤ B t :=
    Eventually.of_forall fun n => half_pos.mono fun t ht =>
      (norm_integral_le_of_norm_le (k.slice t).abs (Eventually.of_forall (b n t))).trans (r t ht)
  have m := Eventually.of_forall (f := atTop) (fun n => (he n).1.1)
  have e := Eventually.of_forall j (f := ae half)
  refine ⟨i.mono' (aestronglyMeasurable_of_tendsto_ae atTop (f := F) (fun n => (he n).1.1) e)
    (half_pos.mono fun t ht => (norm_integral_le_of_norm_le (k.slice t).abs
      (Eventually.of_forall fun s => (Real.norm_eq_abs (f t s)).le)).trans (r t ht)),?_⟩
  exact tendsto_nhds_unique (tendsto_integral_filter_of_dominated_convergence _ m p i e)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (he n).2.symm))

end Weak
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Weak.vanish.limit
