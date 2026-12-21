import LengthGrowth.TwoEnds.ArmRescale
import LengthGrowth.ActualFlow.ModePair

/-! # Local time envelopes for integrals on a fixed unit interval -/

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

def mass (u : ℝ → ℝ) := ∫ s in Ioc (0:ℝ) 1, |u s|

structure Local (f : ℝ → ℝ → ℝ) : Prop where
  slice : ∀ t, Integrable (f t) (endMeasure 1)
  bound : ∀ T : ℝ, ∃ H : ℝ → ℝ, IntegrableOn H (Ioc 0 T) ∧
    ∀ t ∈ Ioc (0:ℝ) T, mass (f t) ≤ H t

theorem Local.add (h : Local f) (k : Local g) :
    Local (fun t s => f t s + g t s) := by
  refine ⟨fun t => (h.slice t).add (k.slice t),fun T => ?_⟩
  obtain ⟨H,r,a⟩ := h.bound T
  obtain ⟨G,j,b⟩ := k.bound T
  refine ⟨H+G,r.add j,fun t ht => le_trans ?_ (add_le_add (a t ht) (b t ht))⟩
  have hf := h.slice t
  have hg := k.slice t
  unfold mass
  rw [← integral_add hf.abs hg.abs]
  exact integral_mono (hf.add hg).abs (hf.abs.add hg.abs) fun _ => abs_add_le _ _

theorem local_cont (c : Continuous (Function.uncurry f)) : Local f := by
  have j : Continuous (fun t => mass (f t)) := by
    have h := (moving_integral (f := fun t z => |f t z|) c.abs).comp
      (continuous_id'.prodMk (continuous_const (y := (1:ℝ))))
    change Continuous (fun t => ∫ s in (0:ℝ)..1, |f t s|) at h
    simpa only [intervalIntegral.integral_of_le zero_le_one,mass] using h
  exact ⟨fun t => ((c.uncurry_left t).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self,
    fun T => ⟨_,j.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self,fun _ _ => le_rfl⟩⟩

theorem Local.mul (h : Local f) (c : Continuous (Function.uncurry g)) :
    Local (fun t s => g t s * f t s) := by
  have k (t : ℝ) : Integrable (fun s => g t s * f t s) (endMeasure 1) := by
    obtain ⟨B,r⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((c.uncurry_left t).continuousOn (s := Icc 0 1))
    exact (h.slice t).bdd_mul (c.uncurry_left t).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs => r _ (Ioc_subset_Icc_self hs))
  refine ⟨k,fun T => ?_⟩
  obtain ⟨H,r,j⟩ := h.bound T
  obtain ⟨B,b⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (c.continuousOn (s := Icc 0 T ×ˢ Icc 0 1))
  refine ⟨fun t => |B| * H t,r.const_mul _,fun t ht =>
    le_trans ?_ (mul_le_mul_of_nonneg_left (j t ht) (abs_nonneg B))⟩
  unfold mass
  rw [← integral_const_mul]
  apply integral_mono_ae (k t).abs ((h.slice t).abs.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [abs_mul]
  have e := b (t,s) ⟨Ioc_subset_Icc_self ht,Ioc_subset_Icc_self hs⟩
  exact mul_le_mul_of_nonneg_right (e.trans (le_abs_self B)) (abs_nonneg _)

end Weak
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Weak.Local.mul
