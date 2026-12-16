import SolitonClassification.ArcArcs

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Images

theorem solution_analytic (m : Marked) : ContDiff ℝ ω m.physical := by
  have a := sole (b:=m.data) (f:=m.physical)
    (fun t => hasDerivAt_pi.mpr fun i => m.system i t)
  rw [←a]
  exact evolution.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

theorem unit_norm (c : ClosedUnitFrenetCurve) (s : ℝ) : ‖tangent c s‖=1 := by
  have h : ‖tangent c s‖^2=1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simpa only [sq] using unit c s
  nlinarith [norm_nonneg (tangent c s)]

theorem regular (m : Marked) : Regular (pos m.curve) 1 := by
  refine ⟨?_,one_pos,fun t => by rw [(pos_rate m.curve t).deriv,unit_norm]⟩
  have x : ContDiff ℝ ω m.curve.x := contDiff_pi.mp (solution_analytic m) .x
  have y : ContDiff ℝ ω m.curve.y := contDiff_pi.mp (solution_analytic m) .y
  unfold pos plane
  exact (Complex.ofRealCLM.contDiff.comp x).add
    ((Complex.ofRealCLM.contDiff.comp y).mul contDiff_const)

theorem regular_self {c : ClosedUnitFrenetCurve} (h : SelfSimilar c) :
    Regular (pos c) 1 := by
  obtain ⟨a,b,x,y,w⟩ := (three_criteria c).2.2.mpr h
  exact regular ⟨c,a,b,x,y,w⟩

theorem Regular.similarity {z : ℝ → ℂ} {a : ℝ} (h : Regular z a) {p : ℂ}
    (u : p≠0) (q : ℂ) : Regular (hom p q ∘ z) (‖p‖*a) := by
  refine ⟨contDiff_const.mul h.smooth |>.add contDiff_const,mul_pos (norm_pos_iff.mpr u) h.pos,?_⟩
  intro t
  have d : HasDerivAt (hom p q ∘ z) (p*deriv z t) t :=
    ((h.derivative t).const_mul p).add_const q
  rw [d.deriv,norm_mul,h.rate]

theorem Regular.reflect {z : ℝ → ℂ} {a : ℝ} (h : Regular z a) :
    Regular (Complex.conjCLE ∘ z) a := by
  refine ⟨Complex.conjCLE.contDiff.comp h.smooth,h.pos,?_⟩
  intro t
  have d := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (h.derivative t)
  rw [d.deriv]
  simpa using h.rate t

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.solution_analytic
#print axioms ClosedSimilarity.ShapeMoments.Shooting.regular_self
#print axioms ClosedSimilarity.ShapeMoments.Shooting.Regular.similarity
#print axioms ClosedSimilarity.ShapeMoments.Shooting.Regular.reflect
