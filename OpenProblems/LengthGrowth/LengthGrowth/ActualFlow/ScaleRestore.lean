import LengthGrowth.ActualFlow.ScaleMain

/-! Recover a solution on the physical quarter arc, starting with the
transformed equation alone. The regularity assumptions are on the
perturbation, without additional assumptions on its reconstruction. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching


def reconstruct (a : Profile) (L b : ℝ → ℝ) (v : ℝ → ℝ → ℝ) (t : ℝ) :=
  restore a (L t) (b t) (v t)

variable {a : Profile} {L b : ℝ → ℝ} {v : ℝ → ℝ → ℝ} {t : ℝ}

theorem reconstruct_joint (a : Profile) (hL : 1 ≤ L t) (hb : |b t| ≤ 1/2)
    (hl : DifferentiableAt ℝ L t) (hd : DifferentiableAt ℝ b t)
    (hv : ∀ x ∈ Icc 0 (L t), DifferentiableAt ℝ (Function.uncurry v) (t,x)) :
    ∀ s ∈ Icc 0 (L t+b t), DifferentiableAt ℝ (Function.uncurry (reconstruct a L b v)) (t,s) := by
  intro s hs
  let m := fun r => stretch (L r) (b r)
  have hm : DifferentiableAt ℝ m t := (stretch_deriv hl.hasDerivAt hd.hasDerivAt hL).differentiableAt
  have hp : 0 < m t := stretch_pos hL hb
  have hq : 0 < L t + b t := by linarith [(abs_le.mp hb).1]
  have ha : s/m t ∈ Icc (0:ℝ) (L t) :=
    ⟨div_nonneg hs.1 hp.le,(div_le_iff₀ hp).mpr (by
      unfold m
      rw [mul_comm,stretch_mul hL]; exact hs.2)⟩
  have h₁ : DifferentiableAt ℝ (fun z : ℝ × ℝ =>
      truncated a (L z.1+b z.1) z.2) (t,s) := by
    have hχ : Differentiable ℝ χ := χ_smooth.differentiable (by simp)
    have hk : Differentiable ℝ a.k := fun x => (a.dk x).differentiableAt
    unfold truncated core cutoff
    fun_prop (disch := exact hq.ne')
  have h₂ : DifferentiableAt ℝ (fun z : ℝ × ℝ => (z.1,z.2/m z.1)) (t,s) := by
    fun_prop (disch := exact hp.ne')
  change DifferentiableAt ℝ (fun z : ℝ × ℝ => restore a (L z.1) (b z.1) (v z.1) z.2) (t,s)
  simp only [restore_eq,Pi.add_apply,physical]
  have h₃ : DifferentiableAt ℝ (Function.uncurry v) ((fun z : ℝ × ℝ => (z.1,z.2/m z.1)) (t,s)) :=
    hv _ ha
  have h₄ := h₃.comp (t,s) h₂
  exact h₁.add h₄

theorem affineAt.restore_original (P : affineAt a L b v t)
    (h : Matching.Front a) (hL : 1 ≤ L t) (hb : |b t| ≤ 1/2) (hs : 1 ≤ L t + b t)
    (hl : HasDerivAt L a.w t) (hv : ContDiff ℝ 4 (v t))
    (hk : ∀ x ∈ Icc 0 (L t), DifferentiableAt ℝ (Function.uncurry v) (t,x)) :
    originalAt (fun r => L r + b r) (reconstruct a L b v) t := by
  have ht : ContDiff ℝ 4 (truncated a (L t+b t)) :=
    contDiff_infty.mp (truncated_smooth a (L t+b t)) 4
  have hr : ContDiff ℝ 4 (reconstruct a L b v t) := by
    rw [reconstruct,restore_eq]
    exact ht.add (physical_smooth _ hv)
  apply (affine_iff h hL hb hs hl hr
    (reconstruct_joint a hL hb hl.differentiableAt P.1.differentiableAt hk)).mp
  have he : pulled a L b (reconstruct a L b v) t = v t := pulled_restore a L b v hL hb
  have hm := (stretch_deriv hl P.1 hL).continuousAt.eventually
    (Ioi_mem_nhds (stretch_pos hL hb))
  unfold affineAt
  rw [he]
  refine ⟨P.1,P.2.1,fun x hx => ?_⟩
  have eq : (fun r => pulled a L b (reconstruct a L b v) r x) =ᶠ[𝓝 t] (fun r => v r x) := by
    filter_upwards [hm] with r hpos
    simp only [pulled,reconstruct,restore_eq,Pi.add_apply,physical,
      mul_div_cancel_left₀ _ (show 0 < stretch (L r) (b r) from hpos).ne',add_sub_cancel_left]
  rw [eq.deriv_eq]
  exact P.2.2 x hx


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.affineAt.restore_original
