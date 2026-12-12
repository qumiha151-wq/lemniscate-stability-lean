import LengthGrowth.ActualFlow.GateCost
import LengthGrowth.ActualFlow.GateModes

/-! The two weighted residual columns and their real linear combinations. -/

noncomputable section
open MeasureTheory
namespace LengthGrowth.RotatingFront.Rows.Join
open Corrector

theorem force_pair {R M N ω η : ℝ} {w v : ℝ → ℝ} (hR : 1 ≤ R) (hω : 0 ≤ ω)
    (hw : UnitMass R M w) (hv : Normalized R N v)
    (hf : FastControl w R M ω η) (hs : Control v R N ω η) :
    ∃ q j : Forcing, ‖q‖^2 ≤ 200*M^2/R^3 ∧ ‖j‖^2 ≤ 32*N^2/R^3 ∧
      Reads q (fun t x => ((Real.exp (η*t)*fastDrift w (fun _ => -ω) R ω t x : ℝ):ℂ)) ∧
      Reads j (fun t x => ((Real.exp (η*t)*driftTerm v (fun _ => -ω) R ω t x : ℝ):ℂ)) := by
  have h : ∀ t : ℝ, 0 ≤ t → |ω + (fun _ : ℝ => -ω) t| ≤ R⁻¹ := by
    intro t _
    rw [add_neg_cancel, abs_zero]
    exact inv_nonneg.mpr (zero_le_one.trans hR)
  obtain ⟨cf,sf⟩ := fast_force (ω := ω) hw hR
  obtain ⟨cs,ss⟩ := slow_force (ω := ω) hv hR
  obtain ⟨q,hq,eq⟩ := cost_lift hR hω cf sf (hf.defect _ continuous_const h)
  obtain ⟨j,hj,ej⟩ := cost_lift hR hω cs ss (hs.defect _ continuous_const h)
  exact ⟨q,j,hq,hj,eq,ej⟩

theorem columns_reads {η : ℝ} {f g : ℝ → ℝ → ℝ} {q j : Forcing}
    (hq : Reads q (fun t x => ((Real.exp (η*t) * f t x : ℝ) : ℂ)))
    (hj : Reads j (fun t x => ((Real.exp (η*t) * g t x : ℝ) : ℂ)))
    (C : ℝ) (z : ℝ × ℝ) :
    Reads (columns C q j z) (fun t x =>
      ((Real.exp (η*t) * (z.1 * f t x + (z.2-C*z.1) * g t x) : ℝ) : ℂ)) := by
  have eq (r : ℝ) (v : Forcing) : (r : ℂ) • v = r • v := by
    change (algebraMap ℝ ℂ r) • v = _
    rw [IsScalarTower.algebraMap_smul]
  have h := (hq.mul (z.1 : ℂ)).add (hj.mul ((z.2-C*z.1 : ℝ) : ℂ))
  rw [eq, eq, ← columns_apply] at h
  filter_upwards [h] with t ht
  filter_upwards [ht] with x hx
  rw [hx]
  push_cast
  ring

theorem pair_reads {R ω η : ℝ} {w v : ℝ → ℝ} {q j : Forcing}
    (hq : Reads q (fun t x => ((Real.exp (η*t)*fastDrift w (fun _ => -ω) R ω t x : ℝ):ℂ)))
    (hj : Reads j (fun t x => ((Real.exp (η*t)*driftTerm v (fun _ => -ω) R ω t x : ℝ):ℂ)))
    (C : ℝ) (z : ℝ × ℝ) :
    Reads (columns C q j z) (fun t x => ((Real.exp (η*t) *
      (z.1 * fastDrift w (fun _ => -ω) R ω t x +
        (z.2-C*z.1) * driftTerm v (fun _ => -ω) R ω t x) : ℝ) : ℂ)) :=
  columns_reads hq hj C z

#print axioms force_pair
#print axioms columns_reads
#print axioms pair_reads

end LengthGrowth.RotatingFront.Rows.Join
