import Migration.Carrier.MovingFrame.DenseInclusion

/-! # Both equations of the time-integral problem pass to dense limits -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MovingFrame

open Frequency Evolution Macro
variable {a b d : ℝ} {w : ℤ → ℂ} {p k r : ℕ}

variable {M : Mat} {q : ℕ} {L : ContinuousData a b →L[ℂ] ContinuousData a b}
  {A : IntegralData a b →L[ℂ] IntegralData a b}
  {J : ContinuousData a b →L[ℂ] IntegralData a b}

theorem dense_evolution {E H : Type*} [TopologicalSpace H] {j : E → H} (d : DenseRange j)
    {y : H → Paths a b} {f : H → Data a b} (c : Continuous y) (g : Continuous f)
    (h : ∀ x, Evolves (y (j x)) (f (j x))) (x : H) : Evolves (y x) (f x) := by
  intro t s
  have v (u : Icc a b) : Continuous (fun z => y z u) :=
    (ContinuousMap.evalCLM ℂ u).continuous.comp c
  have w (u : Icc a b) : Continuous (fun z => cumulative u (f z)) :=
    (cumulative u).continuous.comp g
  exact congrFun (d.equalizer ((v t).sub (v s)) ((w t).sub (w s))
    (funext fun z => h z t s)) x

theorem dense_integral (j : Lifts 0 (incl a b) J)
    {Y : IntegralData a b →L[ℂ] ContinuousData a b}
    {B : IntegralData a b →L[ℂ] IntegralData a b}
    (h : ∀ f, SolvesI A (Y (J f)) (B (J f)) (J f)) (f : IntegralData a b) :
    SolvesI A (Y f) (B f) f where
  trace i := by
    exact congrFun ((dense_inc j).equalizer ((raw 2 i).continuous.comp B.continuous)
      ((incl a b).continuous.comp ((get i).continuous.comp Y.continuous))
      (funext fun x => (h x).trace i)) f
  evolves i := dense_evolution (dense_inc j) ((get i).continuous.comp Y.continuous)
    ((get i).continuous.comp (continuous_id.add (A.continuous.comp B.continuous)))
    (fun x => (h x).evolves i) f

end MovingFrame

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MovingFrame.dense_evolution
#print axioms MigrationGeometry.Carrier.MovingFrame.dense_integral
