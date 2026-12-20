import SolitonClassification.Ray.ParameterFamily

/-! # Joint continuity of all three terminal observations -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray
namespace Varying

variable {L q c : ℝ} {X : Type} [TopologicalSpace X] {z : X → Run L q c} (h : Varying z)
include h

theorem comp {U : Type} [TopologicalSpace U] {f : U → X} (k : Continuous f) :
    Varying (z ∘ f) := ⟨h.r.comp k,h.k.comp k,h.f.comp k,fun y => h.seed (f y)⟩

theorem phase {t : X → ℝ} (s : Continuous t) : Continuous (fun y => (z y).phase (t y)) := by
  let f : X × ℝ → X := Prod.fst
  have d := h.comp (show Continuous f from continuous_fst)
  obtain ⟨u,_,w,_⟩ := d.inputs continuous_snd
  have v := d.stress continuous_snd
  have b : Continuous (fun y => (z y).floor) :=
    continuous_const.div (h.r.pow 4) (fun y => pow_ne_zero _ (z y).pos.ne')
  exact phaseRead_c (h := fun y => (z y).R^6) (d := fun y => (z y).floor)
    (k := fun y => (z y).motion.K) (w := fun y => (z y).motion.w) (f := fun y => (z y).motion.F)
    (h.r.pow 6) b (fun y => (z y).floor_pos) u v w s

theorem heading {t : X → ℝ} (s : Continuous t) (p : ∀ y, 0 < (z y).motion.w (t y)) :
    Continuous (fun y => (z y).heading (t y)) := by
  obtain ⟨_,j,_,e,_⟩ := h.inputs s
  exact e.add (continuous_arcsin.comp (j.div (h.stress s) (fun y => (p y).ne')))

theorem position {t : X → ℝ} (s : Continuous t) :
    Continuous (fun y => ((z y).motion.Y (t y)).re) := by
  obtain ⟨_,_,_,e,g⟩ := h.inputs s
  have f := FC h.k h.f (h.time s)
  simp only [h.seed] at f
  apply Complex.continuous_re.comp
  exact (((Complex.continuous_ofReal.comp g).sub
      ((Complex.continuous_ofReal.comp f).mul (continuous_const (y := Complex.I)))).mul (spin_c.comp e)).div
    ((Complex.continuous_ofReal.comp h.r).pow 3) (fun y => pow_ne_zero _ (z y).nc)

end Varying

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Varying.phase
#print axioms ClosedSimilarity.Limits.Ray.Varying.heading
#print axioms ClosedSimilarity.Limits.Ray.Varying.position
