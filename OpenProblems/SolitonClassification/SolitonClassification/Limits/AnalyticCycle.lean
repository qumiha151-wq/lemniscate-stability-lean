import SolitonClassification.Limits.ValidPaths

/-! # Analytic solutions with a prescribed small nonzero return angle -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

structure Family (q : ℝ) where
  root : q^2=3*γ
  offset : ℝ → ℝ
  wave : ℝ → Box
  param : ℝ → ℝ
  analytic_offset : AnalyticAt ℝ offset 0
  analytic_wave : AnalyticAt ℝ wave 0
  analytic_param : AnalyticAt ℝ param 0
  at_section : offset 0=q
  at_zero : wave 0=base q
  param_zero : param 0=0
  solves : ∀ᶠ e in 𝓝 0, 0<e → Regular e (offset e) (wave e)
  right : ∀ᶠ t in 𝓝 0, angle (param t) (wave (param t))=t
  left : ∀ᶠ e in 𝓝 0, param (angle e (wave e))=e
  signed : ∀ᶠ t in 𝓝 0, t*q<0 → 0<param t

theorem family_exists {q : ℝ} (h : q^2=3*γ) : Nonempty (Family q) := by
  obtain ⟨y,z,i,j,k,b,m⟩ := regular_graph h
  obtain ⟨e,c,r,u,v,w⟩ := invert_angle h j b
  exact ⟨⟨h,y,z,e,i,j,c,k,b,r,m,u,v,w⟩⟩

theorem Family.realized {q : ℝ} (f : Family q) :
    ∀ᶠ t in 𝓝 0, t*q<0 →
      Regular (f.param t) (f.offset (f.param t)) (f.wave (f.param t)) ∧
      angle (f.param t) (f.wave (f.param t))=t := by
  have i := f.analytic_param.continuousAt.tendsto
  rw [f.param_zero] at i
  filter_upwards [i.eventually f.solves,f.right,f.signed] with t m j k
  exact fun a => ⟨m (k a),j⟩

theorem two_signs : Nonempty (Family (√(3*γ))) ∧ Nonempty (Family (-√(3*γ))) := by
  have i := Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ)≤3) γ_pos.le)
  exact ⟨family_exists i,family_exists (by rw [neg_sq,i])⟩

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.family_exists
#print axioms ClosedSimilarity.Limits.Branch.Family.realized
#print axioms ClosedSimilarity.Limits.Branch.two_signs
