import SolitonClassification.ArcImmersions

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Images
open scoped ComplexConjugate

/-- Angular velocity with respect to the given parameter, including
its speed and direction. -/
def Turns (z : ℝ → ℂ) (k : ℝ → ℝ) :=
  ∀ t, HasDerivAt (deriv z) ((k t:ℂ)*Complex.I*deriv z t) t

variable {z w : ℝ → ℂ} {a b : ℝ} {k l : ℝ → ℝ}

theorem Regular.nonzero (d : Regular z a) (t : ℝ) : deriv z t≠0 :=
  norm_pos_iff.mp ((d.rate t).symm ▸ d.pos)

theorem Regular.identified (d : Regular z a) (g : Turns z k) (h : Turns z l) :
    k=l := by
  funext t
  have f := mul_right_cancel₀ (d.nonzero t) ((g t).unique (h t))
  exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero f)

theorem pos_turns (c : ClosedUnitFrenetCurve) : Turns (pos c) c.k := by
  have g : deriv (pos c) = tangent c := funext fun t => (pos_rate c t).deriv
  intro t
  rw [g]
  apply (plane_rate (c.dtx t) (c.dty t)).congr_deriv
  apply Complex.ext <;> simp [tangent,Complex.mul_re,Complex.mul_im]

theorem Turns.similarity (d : Turns z k) (g : Regular z a) (p q : ℂ) :
    Turns (hom p q ∘ z) k := by
  have e : deriv (hom p q ∘ z) = fun t => p*deriv z t := funext fun t =>
    (((g.derivative t).const_mul p).add_const q).deriv
  intro t
  rw [e]
  apply ((d t).const_mul p).congr_deriv
  ring

theorem Turns.reflect (d : Turns z k) (g : Regular z a) :
    Turns (Complex.conjCLE ∘ z) (fun s => -k s) := by
  have e : deriv (Complex.conjCLE ∘ z) = Complex.conjCLE ∘ deriv z := funext fun t =>
    (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (g.derivative t)).deriv
  intro t
  rw [e]
  apply (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (d t)).congr_deriv
  simp

def label (s r t : ℝ) := s+r*t

theorem label_rate (s r t : ℝ) : HasDerivAt (label s r) r t := by
  apply (((hasDerivAt_id' t).const_mul r).const_add s).congr_deriv
  ring

theorem label_deriv (g : Regular z a) (s r : ℝ) :
    deriv (z ∘ label s r)=fun t => (r:ℂ)*deriv z (label s r t) := by
  funext t
  rw [((g.derivative (label s r t)).scomp t (label_rate s r t)).deriv,Complex.real_smul]

theorem Turns.labelled (d : Turns z k) (g : Regular z a) (s r : ℝ) :
    Turns (z ∘ label s r) (fun t => r*k (label s r t)) := by
  intro t
  rw [label_deriv g]
  apply (((d (label s r t)).scomp t (label_rate s r t)).const_mul (r:ℂ)).congr_deriv
  simp only [Complex.ofReal_mul,Complex.real_smul]
  ring

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.Regular.identified
#print axioms ClosedSimilarity.ShapeMoments.Shooting.pos_turns
#print axioms ClosedSimilarity.ShapeMoments.Shooting.Turns.similarity
#print axioms ClosedSimilarity.ShapeMoments.Shooting.Turns.reflect
#print axioms ClosedSimilarity.ShapeMoments.Shooting.Turns.labelled
