import SolitonClassification.ArcSigned

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Images
variable {z : ℝ → ℂ} {L : ℝ} {m : Marked}

theorem complex_period (h : Function.Periodic z L) :
    Function.Periodic (deriv z) L := by
  intro s
  rw [←deriv_comp_add_const]
  exact congrArg (fun u => deriv u s) (funext h)

theorem construct_curve (d : Regular z 1) (u : Turns z m.curve.k)
    (p : Function.Periodic z m.curve.period) :
    ∃ c : ClosedUnitFrenetCurve, pos c=z ∧ SelfSimilar c := by
  let c : ClosedUnitFrenetCurve :=
    { period := m.curve.period
      period_pos := m.curve.period_pos
      x := fun t => (z t).re
      y := fun t => (z t).im
      tx := fun t => (deriv z t).re
      ty := fun t => (deriv z t).im
      k := m.curve.k
      v := m.curve.v
      w := m.curve.w
      dx := fun t => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (d.derivative t)
      dy := fun t => Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (d.derivative t)
      dtx := fun t => by
        apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (u t)).congr_deriv
        simp [Complex.mul_re,Complex.mul_im]
      dty := fun t => by
        apply (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (u t)).congr_deriv
        simp [Complex.mul_re,Complex.mul_im]
      dk := m.curve.dk
      dv := m.curve.dv
      continuous_w := m.curve.continuous_w
      unit := fun t => by
        have a : ‖deriv z t‖^2=1 := by rw [d.rate,one_pow]
        rw [Complex.sq_norm,Complex.normSq_apply] at a
        simpa only [sq] using a
      periodic_x := fun t => congrArg Complex.re (p t)
      periodic_y := fun t => congrArg Complex.im (p t)
      periodic_tx := fun t => congrArg Complex.re (complex_period p t)
      periodic_ty := fun t => congrArg Complex.im (complex_period p t)
      periodic_k := m.curve.periodic_k
      periodic_v := m.curve.periodic_v }
  refine ⟨c,?_,solves_self (carry (m:=m) rfl)⟩
  funext t
  exact Complex.ext (plane_re _ _) (plane_im _ _)

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.complex_period
#print axioms ClosedSimilarity.ShapeMoments.Shooting.construct_curve
