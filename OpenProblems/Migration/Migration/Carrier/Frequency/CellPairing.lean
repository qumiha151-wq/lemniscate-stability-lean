import Migration.Carrier.Frequency.CoefficientInverses

/-! # Analysis of continuous data agrees with the integral against each eigenfunction -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency

def pairing (f g : ℝ → ℂ) := avg (fun x => conj (f x)*g x)

variable {u v f : ℝ → ℂ} {ξ : ℝ}
namespace CellBasis
variable (B : CellBasis u v ξ)

theorem analyze_cf (q : Twisted ξ f) (c : Continuous f) (i : B.I) :
    analyze ξ B.F (cf ξ f) i = inner ℂ (B.b i) (toCell q c) := by
  simp only [analyze,B.mode,inner_conj_symm,smul_eq_mul,toCell_cf q c]
  exact modes.tsum_inner_mul_inner _ _

theorem reconstruct_cf (q : Twisted ξ f) (c : Continuous f) :
    synth ξ B.F (analyze ξ B.F (cf ξ f)) = cf ξ f := by
  funext n
  simp only [synth,B.analyze_cf q c,B.mode,smul_eq_mul,toCell_cf q c]
  exact B.b.tsum_inner_mul_inner _ _

theorem analyze_pairing (h : |ξ| ≤ 1) (c : Continuous f) (i : B.I) :
    analyze ξ B.F (cf ξ f) i = pairing (B.F i) f := by
  let z := fun n => conj (cf ξ (B.F i) n)
  let g := fun x => conj (B.F i x)
  let M := fun n x => conj (Frequency.mode ξ n x)
  have t (x) : HasSum (fun n => z n * M n x) (g x) := by
    simpa only [z,M,g,Complex.conjCLE_apply,map_mul,Function.comp_def] using
      (B.system.expansion h i x).map Complex.conjCLE Complex.conjCLE.continuous
  have y : Summable (fun n => ‖z n‖) := by
    simpa only [z,RCLike.norm_conj] using (B.system.fast h i).summable_norm
  have b (n x) : ‖M n x‖ = 1 := by simp only [M,RCLike.norm_conj,mode_norm]
  have a := avg_product y c (M := M) (fun n => (mode_cont ξ n).star) b t
  simpa only [analyze,cf,smul_eq_mul,z,M,pairing,g] using a.tsum_eq

end CellBasis

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.CellBasis.analyze_cf
#print axioms MigrationGeometry.Carrier.Frequency.CellBasis.reconstruct_cf
#print axioms MigrationGeometry.Carrier.Frequency.CellBasis.analyze_pairing
