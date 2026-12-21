import PenalizedMigration.Carrier.SignedEquation

/-! # The chosen signed traversal is independent of the coefficient -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Signed
open Gap Gap.Penalty Repeat Degree RestartDuhamel.Charge
variable {X : ℝ → ℂ} {F : ℝ → ℝ → ℂ} {R T a r B Γ γ δ L : ℝ} {v : ℂ} {n m : ℤ}

theorem transfer (p : Common T Γ (B*|(n:ℝ)|) a X) (d : n ≠ 0) (k : 0 ≤ B) :
    ∃ U, length U = |(n:ℝ)| * length X ∧ energy U = |(n:ℝ)| * energy X ∧
      Target n T Γ B a U := by
  obtain ⟨m,r,j,y,z⟩ := choose_lap p.simple d
  have b : length (lap m X) = |(n:ℝ)| * length X := (lap_length p.simple.per p.simple.reg r).trans (by rw [j])
  refine ⟨lap m X,b,?_,p.duration,p.allowance,y,z,fun γ u => ?_⟩
  · rw [lap_energy p.simple.per (p.smooth.of_le (by decide)) p.simple.regular r,j]
  obtain ⟨F,f,l,g,h⟩ := p.result (mul_nonneg k (abs_nonneg _)) u
  have w := physical f r
  have i : covers m F 0 = lap m X := by rw [covers,l]
  refine ⟨_,w,i,fun t e => preserve (physical_iff.mp w).slab (left_mem_Icc.mpr p.duration.le)
    (by rw [i]; exact y) e,?_,?_⟩
  · rw [b,covers,lap_gap p.simple.per (f.slices _ (right_mem_Icc.mpr f.pos.le)).1 r,← mul_assoc]
    exact g
  rw [b,← mul_assoc]
  exact fun x => h (m*x)

theorem Target.restrict (p : Target n T Γ B a X) (d : γ ≤ Γ) :
    Target n T γ B a X :=
  ⟨p.duration,p.margin,p.start,p.simple,fun _ u => p.flows _ ⟨u.1,u.2.trans d⟩⟩

end Signed

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Signed.transfer
#print axioms MigrationGeometry.Carrier.Signed.Target.restrict
