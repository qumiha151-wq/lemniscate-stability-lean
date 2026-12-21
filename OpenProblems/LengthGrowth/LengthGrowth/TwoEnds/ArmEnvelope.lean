import LengthGrowth.TwoEnds.IntegralEnvelope
import LengthGrowth.ActualFlow.PassScale

/-! # Time integration for the rescaled arm without pointwise time regularity -/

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

theorem mass_le (h : MemLp u 2 (endMeasure 1)) : mass u ≤ endNorm 1 u := by
  have e := modePair_bound h.abs (continuous_const (y := (1:ℝ))) (fun _ => le_of_eq abs_one)
  simp only [modePair,mul_one,endNorm,Pi.abs_apply,sq_abs] at e
  exact (le_abs_self _).trans e

theorem forcing (F : Forcing) (h : ∀ t, 1 ≤ L t) :
    Local (fun t s => (F t (L t*s)).re) := by
  have e (t : ℝ) : MemLp (fun s => (F t (L t*s)).re) 2 (endMeasure 1) :=
    pass_scale_mem (h t) (read_memLp (F t) (u := fun s => (F t s).re)
      (Eventually.of_forall fun _ => rfl))
  refine ⟨fun t => (e t).integrable (by norm_num),fun T => ?_⟩
  have a : endMeasure T ≤ half := Measure.restrict_mono (fun _ hs => hs.1) le_rfl
  refine ⟨fun t => ‖F t‖,((Lp.memLp F).norm.mono_measure a).integrable (by norm_num),
    fun t _ => (mass_le (e t)).trans ?_⟩
  exact (pass_scale_norm (h t) (fun s => (F t s).re)).trans
    (read_norm (F t) (Eventually.of_forall fun _ => rfl))

theorem flat_cont (c : Continuous (Function.uncurry f)) (l w : ℝ) :
    Continuous (Function.uncurry (flat l w f)) :=
  c.comp (continuous_fst.prodMk (((length_cont l w).comp continuous_fst).mul continuous_snd))

end Weak
open Weak
namespace Gauge.Strip
variable (S : Strip a η C)

theorem value_cont (hx : S.In x) :
    Continuous (Function.uncurry (S.P.unitValue x)) :=
  flat_cont (S.curvature_cont hx) S.l a.w

theorem unit_local (hx : S.In x) : Local (S.P.unitRate x) := by
  have e := Weak.forcing (S.P.space x).2 S.length
  have c : Continuous (Function.uncurry (fun t (_ : ℝ) => S.P.sign * exp (-η*t))) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst))
  have b : Continuous (Function.uncurry (fun t s => Cut.motion a (S.len t) s)) :=
    Wing.background S.initial S.speed.le
  have u := Weak.local_cont (flat_cont b S.l a.w)
  have v := flat_cont (S.spatial_cont hx) S.l a.w
  have r : Continuous (Function.uncurry (fun t s =>
      a.w*s * flat S.l a.w (S.P.spatialRate x) t s)) :=
    (continuous_const.mul continuous_snd).mul v
  exact ((e.mul c).add u).add (local_cont r)

end Gauge.Strip
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Gauge.Strip.unit_local
