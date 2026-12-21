import Migration.Carrier.DifferenceDerivative

/-! # Rules for complex coordinates and the polynomial curvature remainder -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {e x : E → ℝ} {K : Set E}

theorem Expands.fst {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f g : E → F × G}
    (h : Expands e K f g) :
    Expands e K (fun p => (f p).1) (fun p => (g p).1) := h.map (.fst ℝ F G)

theorem Expands.snd {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f g : E → F × G}
    (h : Expands e K f g) :
    Expands e K (fun p => (f p).2) (fun p => (g p).2) := h.map (.snd ℝ F G)

variable {a b c A B D : E → ℂ}

theorem Expands.re (h : Expands e K a A) :
    Expands e K (fun p => (a p).re) (fun p => (A p).re) := h.map Complex.reCLM

theorem Expands.im (h : Expands e K a A) :
    Expands e K (fun p => (a p).im) (fun p => (A p).im) := h.map Complex.imCLM

theorem Expands.bar (h : Expands e K a A) :
    Expands e K (fun p => conj (a p)) (fun p => conj (A p)) :=
  h.map Complex.conjCLE.toContinuousLinearMap

theorem Expands.rest (h : Expands e K a A) (j : Expands e K b B)
    (l : Expands e K c D) (d : ∀ p ∈ K, ContDiffAt ℝ ∞ x p) :
    Expands e K (fun p => Modulation.rest (x p) (a p) (b p) (c p))
      (fun p => Modulation.rest (x p) (A p) (B p) (D p)) := by
  have t := Expands.fixed (K := K) (f := fun p => k (x p)) e
    fun p hp => k_smooth.contDiffAt.comp p (d p hp)
  have y := t.add h.im
  exact ((((l.im.sub (((Expands.const e K (3:ℝ)).mul h.re).mul j.im)).sub (j.re.mul y)).add
    (((Expands.const e K (2:ℝ)).mul (h.re.pow 2)).mul y)).add
      (((Expands.const e K (3/2:ℝ)).mul t).mul (h.im.pow 2))).add
      ((h.im.pow 3).div (Expands.const e K (2:ℝ)) (by intros; norm_num) (by intros; norm_num))

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Expands.bar
#print axioms MigrationGeometry.Carrier.Modulation.Expands.rest
