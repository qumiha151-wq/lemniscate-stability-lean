import Migration.Carrier.TangentControl

/-! # Exponential decay with a rate fixed by the initial energy and displacement -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Slice
variable {U : ℝ → Slice} {D P t : ℝ}

structure History (U : ℝ → Slice) (P : ℝ) : Prop where
  horizontal : ∀ t ≥ 0, (U t).Horizontal
  fixed : ∀ t ≥ 0, (U t).advance = P
  width : ContinuousOn (fun t => (U t).span) (Ici 0)
  cont : ContinuousOn (fun t => (U t).energy) (Ici 0)
  law : ∀ t > 0, HasDerivAt (fun x => (U x).energy) (-(U t).loss) t

theorem decreasing {f : ℝ → ℝ} (c : ContinuousOn f (Ici 0))
    (h : ∀ t > 0, ∃ x ≤ 0, HasDerivAt f x t) :
    AntitoneOn f (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) c
  · rw [interior_Ici]
    intro t r
    obtain ⟨x,_,d⟩ := h t r
    exact d.differentiableAt.differentiableWithinAt
  rw [interior_Ici]
  intro t r
  obtain ⟨x,j,d⟩ := h t r
  exact d.deriv.trans_le j

theorem History.path (h : History U P) : Path U P := by
  have q := decreasing h.cont (fun t r => ⟨_,neg_nonpos.mpr (U t).loss_nn,h.law t r⟩)
  exact ⟨h.horizontal,h.fixed,h.width,fun t r => q (mem_Ici.mpr le_rfl) (mem_Ici.mpr r) r⟩

def decay (P D : ℝ) := 512 * cos (D/2)^6 / P^4

theorem decay_pos (p : 0 < P) (h : D ∈ Ico 0 π) : 0 < decay P D := by
  have c : 0 < cos (D/2) := cos_pos_of_mem_Ioo
    ⟨by linarith [h.1,pi_pos],by linarith [h.2]⟩
  unfold decay; positivity

theorem History.exp_bound (h : History U P) (d : D < π)
    (u : ∀ t ≥ 0, (U t).span ≤ D) (t : ℝ) (r : 0 ≤ t) :
    (U t).energy ≤ (U 0).energy * exp (-decay P D*t) := by
  let c := decay P D
  have m : AntitoneOn (fun s => (U s).energy * exp (c*s)) (Ici 0) := by
    apply decreasing (h.cont.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn)
    intro s v
    have e := (U s).fixed_gap (h.horizontal _ v.le) (u _ v.le) d
    rw [h.fixed s v.le] at e
    change c * (U s).energy ≤ (U s).loss at e
    refine ⟨_,?_,(h.law s v).mul (((hasDerivAt_id' s).const_mul c).exp)⟩
    simp only [mul_one,Function.comp_apply,Pi.mul_apply,id_eq,show decay P D = c from rfl]
    linarith [mul_le_mul_of_nonneg_right e (Real.exp_pos (c*s)).le]
  have e : (U t).energy * exp (c*t) ≤ (U 0).energy * exp (c*0) := m (mem_Ici.mpr le_rfl) (mem_Ici.mpr r) r
  rw [mul_zero,exp_zero,mul_one] at e
  rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  exact e

end Slice

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Slice.History.path
#print axioms MigrationGeometry.Carrier.Slice.History.exp_bound
