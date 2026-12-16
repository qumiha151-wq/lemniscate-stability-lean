import Migration.WaveInverse

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace MigrationGeometry.Wave
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Sheet
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {I : Set ℝ} (p : Sheet I E) {t : ℝ} (ht : t ∈ I) (e : E →L[ℝ] ℝ)
def quadratic (t x : ℝ) :=
  -(p.a * e (p.X t x)^2 + e (p.W t x)^2) / 2

include ht in
theorem projected (x : ℝ) : HasDerivAt (p.quadratic e t) (e (p.G t x) * e (p.V t x)) x := by
  have u := e.hasFDerivAt.comp_hasDerivAt x (p.dx t ht x)
  have v := e.hasFDerivAt.comp_hasDerivAt x (p.equation t ht x)
  have z := ((((u.pow 2).const_mul p.a).add (v.pow 2)).neg).div_const 2
  have h := (p.positive ht x).ne'
  convert z using 1 <;> try rfl
  simp only [Function.comp_apply,map_smul,map_add,smul_eq_mul]
  norm_num
  field_simp
  ring

include ht in
theorem annihilate {P : ℝ} (hx : Function.Periodic (p.X t) P)
    (hd : Function.Periodic (p.D t) P) (cd : Continuous (p.D t)) :
    ∫ x in (0:ℝ)..P, e (p.G t x) * e (p.V t x) = 0 := by
  have per : Function.Periodic (p.quadratic e t) P := by
    intro z
    unfold quadratic W
    rw [hx z,hd z,periodic_speed ht hx z]
  have cg : Continuous (p.G t) := by
    have cw : Continuous (p.W t) := continuous_iff_continuousAt.mpr
      fun x => (p.equation t ht x).continuousAt
    have r : p.G t = fun x => (p.D t x)⁻¹ • p.W t x := by
      ext1 x
      rw [W,inv_smul_smul₀ (p.positive ht x).ne']
    rw [r]
    exact (cd.inv₀ (fun z => (p.positive ht z).ne')).smul cw
  have cv : Continuous (p.V t) := continuous_iff_continuousAt.mpr
    fun x => (p.dxt t ht x).continuousAt
  have h := (e.continuous.comp cg).mul (e.continuous.comp cv)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => p.projected ht e z)
    (h.intervalIntegrable 0 P),show P = 0+P from (zero_add _).symm,per 0,sub_self]

end Sheet

end MigrationGeometry.Wave
#print axioms MigrationGeometry.Wave.Sheet.projected
#print axioms MigrationGeometry.Wave.Sheet.annihilate
