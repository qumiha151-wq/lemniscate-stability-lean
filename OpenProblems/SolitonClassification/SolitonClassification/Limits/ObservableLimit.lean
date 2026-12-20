import SolitonClassification.Limits.RelativeDirection

/-! # The slow variables are recovered from the physical position and stress limit -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Selected
namespace Convergence
variable {p : ℕ → Profile} {Y W : ℝ → ℂ} (a : Convergence (fun n => (p n).slow) Y W)
    (e : Ellipse Y W) (g : ∀ n, (p n).circuit.slow.Chart)

def observed (Y W : ℝ → ℂ) : Slow where
  x t := (Y t*conj (axis W t)).re/radius W t
  y t := (Y t*conj (axis W t)).im/radius W t
  w t := ‖W t‖
  axis t := (axis W t*conj (axis W 0))^2
  speed t := 1/radius W t

include a e
theorem approach :
    Approach (fun n => Physical.arc (g n)) (fun n => Exponential.Orbit.speed (p n).circuit true)
      (observed Y W) := by
  have u (t : ℝ) := (e.2.2.2.2.2.2 t).1
  have w (s : ℝ) := a.load_limit (u s)
  have r (s : ℝ) := (a.norm s).sqrt
  refine ⟨fun s => ?_,fun s => ?_,fun s => ?_,fun s => ?_,fun s => ?_,u,fun s =>
    div_pos one_pos (radius_pos (u s))⟩
  · have i := ((Complex.continuous_re.tendsto _).comp (w s)).div (r s) (radius_pos (u s)).ne'
    simp only [Function.comp_def,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
      Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero] at i
    exact i.congr fun _ => (Profile.arc_x _ _ _).symm
  · have i := ((Complex.continuous_im.tendsto _).comp (w s)).div (r s) (radius_pos (u s)).ne'
    simp only [Function.comp_def,Complex.add_im,Complex.ofReal_re,Complex.mul_im,Complex.I_re,
      Complex.I_im,Complex.ofReal_im,mul_one,mul_zero,zero_add,add_zero] at i
    exact i.congr fun _ => (Profile.arc_y _ _ _).symm
  · exact (a.norm s).congr fun t => congrFun (p t.1).circuit_w.symm t.2
  · have b := (a.direction (u 0)).comp (at_focus 0)
    have k := b.comp (show Tendsto Prod.fst (focus s) atTop from tendsto_fst)
    exact (((a.direction (u s)).mul k.star).pow 2).congr fun _ => (Profile.arc_axis _ _ _).symm
  exact ((tendsto_const_nhds (x:=(1:ℝ))).div (r s) (radius_pos (u s)).ne').congr fun _ =>
    (Profile.arc_speed _ _).symm

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.approach
