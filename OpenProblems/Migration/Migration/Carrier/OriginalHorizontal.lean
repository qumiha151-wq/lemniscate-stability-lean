import Migration.Carrier.NormalizedRemainder

/-! # The unweighted horizontal differential has the same three classes of error -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Modulation
namespace Horizontal
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e : ℝ}
variable (h : Control Y J δ) (r : Cyclic Y) (c : IsCompact J)
include h r c

def columnMap : ℂ →L[ℝ] Fields := ContinuousLinearMap.inl ℝ ℂ (ℂ × ℂ × ℂ × ℂ)

def principal (Y : ℝ → ℝ → ℂ) (p : CellPoint) (a j w : ℂ) :=
  transverse p.2.1 (slowOp p.1 (sample Y p).z (sample Y p).a a j w / (sample Y p).z)

omit h r c in
theorem principal_eq {p : CellPoint} (u : (sample Y p).z ≠ 0) (a j w : ℂ) :
    speedPower Y p * symbol p.1 p.2.1 (sample Y p).z (sample Y p).a a j w =
      Horizontal.principal Y p a j w := by
  rw [symbol,weight_act u,transverse_scale,speedPower,
    inv_mul_cancel_left₀ (pow_ne_zero 4 (norm_ne_zero_iff.mpr u))]
  rfl

theorem normalized :
    ∃ (A : CellPoint → ℂ →L[ℝ] ℝ) (B : CellPoint → Fields →L[ℝ] ℝ)
      (D : CellPoint → High →L[ℝ] ℝ),
      Coefficient J δ A ∧ Coefficient J δ B ∧ Coefficient J δ D ∧
      ∀ p ∈ region J δ, ∀ a j w q,
        original Y p (low a j w + high p.2.1 q) =
          principal Y p a j w + p.1^2*A p (a/drift) +
            p.1*B p (secondTime j w) + D p q := by
  obtain ⟨A,B,u,v,m⟩ := h.low_factors r c
  have f : Coefficient J δ (fun _ => columnMap) := coefficient_mk c
    (fun _ _ => contDiffAt_const) fun _ => ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  have l : Coefficient J δ (fun p => matrix p.2.1) := coefficient_mk c
    (fun p _ => matrix_smooth.contDiffAt.comp p contDiffAt_snd.fst)
    fun _ => ⟨fun _ _ => matrix_period,fun _ _ _ => rfl⟩
  have i := h.power r c
  have y := h.adjustment r c
  have k := (i.scalar u c).add (y.comp f c) c
  have n := (i.scalar v c).add ((step_coefficient c).scalar y c) c
  refine ⟨_,_,_,k,n,(h.normalized_coefficient r c).comp l c,?_⟩
  intro p hp a j w q
  have z : (sample Y p).z ≠ 0 := h.base.regular _ hp.2 _
  rw [map_add,ContinuousLinearMap.comp_apply,matrix_apply,← principal_eq z]
  congr 1
  rw [original,add_apply,smul_apply,smul_apply,m p hp,low,map_add]
  simp only [speedPower,add_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    show ∀ t, columnMap t = Scale.column t from fun t => rfl]
  ring

end Horizontal

end Modulation

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Modulation.Horizontal.principal_eq
#print axioms MigrationGeometry.Carrier.Modulation.Horizontal.normalized
