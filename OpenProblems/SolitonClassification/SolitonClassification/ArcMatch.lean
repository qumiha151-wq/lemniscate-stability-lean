import SolitonClassification.ArcTurns

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Images
variable {z w : ℝ → ℂ} {a b : ℝ} {k : ℝ → ℝ}

theorem constant_complex {f : ℝ → ℂ} (d : ∀ t, HasDerivAt f 0 t) (t : ℝ) :
    f t=f 0 :=
  is_const_of_deriv_eq_zero (show Differentiable ℝ f from fun x => (d x).differentiableAt)
    (fun x => (d x).deriv) t 0

theorem same_turns (d : Regular z a) (e : Regular w b)
    (u : Turns z k) (v : Turns w k) :
    ∃ p q : ℂ, p≠0 ∧ w=hom p q ∘ z := by
  let P := fun t => deriv w t / deriv z t
  have g (t) : HasDerivAt P 0 t := by
    apply ((v t).div (u t) (d.nonzero _)).congr_deriv
    rw [show (k t:ℂ)*Complex.I*deriv w t*deriv z t - deriv w t*
        ((k t:ℂ)*Complex.I*deriv z t)=0 by ring,zero_div]
  let Q := fun t => w t - P 0*z t
  have r (t) : HasDerivAt Q 0 t := by
    apply ((e.derivative t).sub ((d.derivative t).const_mul (P 0))).congr_deriv
    rw [←constant_complex g t]
    unfold P
    rw [div_mul_cancel₀ _ (d.nonzero _),sub_self]
  refine ⟨P 0,Q 0,div_ne_zero (e.nonzero _) (d.nonzero _),funext fun t => ?_⟩
  have a := constant_complex r t
  change w t-P 0*z t=Q 0 at a
  exact (sub_eq_iff_eq_add'.mp a)

theorem Regular.labelled (d : Regular z a) (s : ℝ) {r : ℝ} (g : r≠0) :
    Regular (z ∘ label s r) (|r| * a) := by
  refine ⟨d.smooth.comp (by unfold label;fun_prop),mul_pos (abs_pos.mpr g) d.pos,fun t => ?_⟩
  rw [label_deriv d,norm_mul,Complex.norm_real,Real.norm_eq_abs,d.rate]

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.same_turns
#print axioms ClosedSimilarity.ShapeMoments.Shooting.Regular.labelled
