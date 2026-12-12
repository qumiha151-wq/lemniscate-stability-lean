import LengthGrowth.ActualFlow.ScaleTime
import LengthGrowth.ActualFlow.ScaleJets

/-! Temporal derivative of the cut profile at a fixed fraction of the
physical length. Both the length and the point of evaluation vary. -/

noncomputable section
namespace LengthGrowth.RotatingFront.Rows.Join

theorem pass_cut (a : Profile) {l : ℝ → ℝ} {t c : ℝ} (hl : 0 < l t)
    (hd : HasDerivAt l c t) (z : ℝ) :
    HasDerivAt (fun τ => truncated a (l τ) (l τ * z))
      (c * (rate (l t) 1 (4*(l t*z)) * (a.k (l t*z) - 1) +
        z * deriv (truncated a (l t)) (l t * z))) t := by
  have hj : DifferentiableAt ℝ (fun p : ℝ × ℝ => truncated a (l p.1) p.2) (t,l t*z) := by
    have hχ : Differentiable ℝ χ := χ_smooth.differentiable (by simp)
    have hk : Differentiable ℝ a.k := fun x => (a.dk x).differentiableAt
    have he := hd.differentiableAt
    unfold truncated core cutoff
    fun_prop (disch := exact hl.ne')
  have hx : HasDerivAt (fun y => l t * y) (l t) z := by
    simpa using (hasDerivAt_id' z).const_mul (l t)
  have hs := ((truncated_smooth a (l t)).differentiable (by simp) (l t*z)).hasDerivAt
  have ht := truncated_time a hl (G := -c) (by simpa using hd) (l t*z)
  apply (pull_chain (f := fun r => truncated a (l r)) (x := z)
    hd.differentiableAt hl.ne' hj).congr_deriv
  have hs' : HasDerivAt (fun y => truncated a (l t) (l t * y))
      (deriv (truncated a (l t)) (l t*z) * l t) z := hs.comp z hx
  rw [ht.deriv, hd.deriv, hs'.deriv]
  field_simp

#print axioms pass_cut

end LengthGrowth.RotatingFront.Rows.Join
