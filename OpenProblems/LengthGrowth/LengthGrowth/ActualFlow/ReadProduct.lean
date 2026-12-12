import LengthGrowth.ActualFlow.EndReduced
import LengthGrowth.ActualFlow.RowsUnique
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! A jointly measurable representative of every iterated L² load.
Differentiate a continuous primitive instead of evaluating a quotient at
a spatial point. This gives the spatial equality for each fixed time. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 750000

private def loadPrimitive (h : H) (x : ℝ) := rep 0 h (max x 0)

private theorem loadPrimitive_cont : Continuous (Function.uncurry loadPrimitive) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have h : Tendsto (fun q : H × ℝ =>
      Real.sqrt |max q.2 0 - max p.2 0| * ‖q.1‖) (𝓝 p) (𝓝 0) := by
    have c : Continuous (fun q : H × ℝ => Real.sqrt |max q.2 0 - max p.2 0| * ‖q.1‖) := by
      fun_prop
    simpa using c.tendsto p
  have diff : Tendsto (fun q : H × ℝ => loadPrimitive q.1 q.2 - loadPrimitive q.1 p.2)
      (𝓝 p) (𝓝 0) := by
    refine squeeze_zero_norm (fun q => ?_) h
    have b := holder (Lp.memLp q.1) (rep_ftc 0 q.1)
      (le_max_right p.2 0) (le_max_right q.2 0)
    rw [Lp.toLp_coeFn] at b
    exact b
  have cp : Continuous (fun q : H × ℝ => loadPrimitive q.1 p.2) :=
    (rep_cont (max p.2 0) (le_max_right _ _)).comp
      ((continuous_const (y := (0 : H))).prodMk continuous_fst)
  change Tendsto (fun q : H × ℝ => loadPrimitive q.1 q.2) (𝓝 p) (𝓝 (loadPrimitive p.1 p.2))
  simpa only [sub_add_cancel,zero_add] using diff.add (cp.tendsto p)

def readProduct (g : Forcing) (t x : ℝ) : ℂ := deriv (loadPrimitive (g t)) x

private theorem joint_derivative {E : Type} [MetricSpace E] {f : E → ℝ → ℂ} {u : ℝ → E}
    (hf : Continuous (Function.uncurry f)) (hu : StronglyMeasurable u) :
    Measurable (Function.uncurry (fun t x => deriv (f (u t)) x)) := by
  borelize E
  have hm := measurable_deriv_with_param hf
  have ht : Measurable (fun p : ℝ × ℝ => (u p.1,p.2)) :=
    (hu.measurable.comp measurable_fst).prodMk measurable_snd
  exact hm.comp ht

theorem readProduct_meas (g : Forcing) : Measurable (Function.uncurry (readProduct g)) :=
  joint_derivative loadPrimitive_cont (Lp.stronglyMeasurable g)

theorem readProduct_slice (g : Forcing) (t : ℝ) : ⇑(g t) =ᵐ[half] readProduct g t := by
  filter_upwards [half_pos,rep_deriv_ae 0 (g t)] with x hx hd
  have he : loadPrimitive (g t) =ᶠ[𝓝 x] rep 0 (g t) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [loadPrimitive,max_eq_left hy.le]
  exact (he.deriv_eq.trans hd.deriv).symm

theorem readProduct_reads (g : Forcing) : Reads g (readProduct g) :=
  Eventually.of_forall (readProduct_slice g)

theorem read_product (g : Forcing) :
    ∃ f : ℝ → ℝ → ℂ, Measurable (Function.uncurry f) ∧ Reads g f :=
  ⟨readProduct g,readProduct_meas g,readProduct_reads g⟩

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.readProduct_slice
#print axioms LengthGrowth.RotatingFront.Rows.Join.readProduct_meas
#print axioms LengthGrowth.RotatingFront.Rows.Join.read_product
