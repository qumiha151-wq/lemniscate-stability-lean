import LengthGrowth.ActualFlow.RowsRoots
import LengthGrowth.ActualFlow.RowsModes
noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows

set_option maxHeartbeats 800000

theorem in_range {z : ℂ} (hz : -(1/4) ≤ z.re) {t : ℝ} (ht : 0 < t) :
    ∃ d : D, pencil (farL 0) z d = modeH t (by simpa) := by
  obtain ⟨b,c,hb,hc,hne,eb,ec⟩ := decaying_roots hz
  obtain ⟨u,v,h₀,h₂⟩ := even_traces t _ _ hne
  obtain ⟨d,hd⟩ := three_modes (a := (t:ℂ)) (by simpa) hb hc h₀ h₂ z
  rw [eb,ec,mul_zero,mul_zero,zero_smul,zero_smul,add_zero,add_zero] at hd
  refine ⟨((t:ℂ)^4 + 5/2*(t:ℂ)^2 + 2 + z)⁻¹ • d,?_⟩
  rw [map_smul,hd,inv_smul_smul₀ (positive_symbol hz t)]

theorem moments_zero {z : ℂ} (hz : -(1/4) ≤ z.re) (f : H)
    (hf : ∀ d : D, inner ℂ (pencil (farL 0) z d) f = 0) (t : ℝ) (ht : 0 < t) :
    (∫ s : ℝ, (Real.exp (-t*s) : ℂ) * f s ∂half) = 0 := by
  obtain ⟨d,e⟩ := in_range hz ht
  have he := hf d
  rw [e,L2.inner_def] at he
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [modeH_ae (t:ℂ) (by simpa)] with s hs
  rw [hs,mode,RCLike.inner_apply,← Complex.ofReal_neg,← Complex.ofReal_mul,← Complex.ofReal_exp]
  rw [Complex.conj_ofReal,mul_comm]

end LengthGrowth.RotatingFront.Rows

#print axioms LengthGrowth.RotatingFront.Rows.moments_zero
