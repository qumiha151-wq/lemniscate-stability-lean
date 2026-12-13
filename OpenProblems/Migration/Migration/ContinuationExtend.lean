import Migration.ContinuationHorizon
import Migration.ContinuationSplice

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


variable {h : ℝ} {θ : ℝ → ℝ → ℝ}

/-- Reach any specified physical time while retaining the entire given path.
The induction keeps the path unchanged once the target is reached. -/
theorem PhasePath.extend (p : PhasePath h θ) (hh : 0<h) {r : ℝ} (hr : 0<r)
    (cl : ClosedAngle r (θ 0)) {T : ℝ} (ht : 0<T) :
    ∃ (k : ℝ) (χ : ℝ → ℝ → ℝ), h ≤ k ∧ PhasePath k χ ∧
      (∀ t ∈ Icc 0 h, χ t = θ t) ∧ T ≤ runTime r χ k := by
  obtain ⟨H,δ,_,hp,restart⟩ := uniform_restart (p.periodic 0) (p.smooth 0) hr cl ht
  have iter (n : ℕ) : ∃ (k : ℝ) (χ : ℝ → ℝ → ℝ), h ≤ k ∧ PhasePath k χ ∧
      (∀ t ∈ Icc 0 h, χ t = θ t) ∧ (T ≤ runTime r χ k ∨ h + n*δ ≤ k) := by
    induction n with
    | zero => exact ⟨h,θ,le_rfl,p,fun _ _ => rfl,Or.inr (by simp)⟩
    | succ n ih =>
      obtain ⟨k,χ,hk,q,eq,hq⟩ := ih
      rcases le_or_gt T (runTime r χ k) with done|before
      · exact ⟨k,χ,hk,q,eq,Or.inl done⟩
      obtain ⟨_,ψ,u,seam⟩ := restart k χ (hh.trans_le hk) q (eq 0 ⟨le_rfl,hh.le⟩) before
      obtain ⟨path,w,left,_⟩ := q.splice u (hh.trans_le hk) hp seam.symm
      refine ⟨k+δ,path,hk.trans (le_add_of_nonneg_right hp.le),w,?_,Or.inr ?_⟩
      · exact fun t a => (left t ⟨a.1,a.2.trans hk⟩).trans (eq t a)
      · rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
        exact add_le_add (hq.resolve_left before.not_ge) le_rfl
  obtain ⟨n,hn⟩ := exists_nat_gt (H/δ)
  obtain ⟨k,χ,hk,q,eq,hq⟩ := iter n
  refine ⟨k,χ,hk,q,eq,?_⟩
  by_contra! before
  have a := (restart k χ (hh.trans_le hk) q (eq 0 ⟨le_rfl,hh.le⟩) before).1
  linarith only [a, (div_lt_iff₀ hp).mp hn, hq.resolve_left before.not_ge, hh]

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.extend
