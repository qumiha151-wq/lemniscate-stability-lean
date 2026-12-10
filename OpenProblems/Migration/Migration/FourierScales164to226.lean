import Migration.FourierSpectrum164to226

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input.SourceBatch164to226
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem registered_roots : sources.all (fun s=>decide
    (s.arrays.rootDen=4096 ∧ 18741≤s.arrays.rootNum ∧ s.arrays.rootNum≤57814))=true := by
  decide +kernel

theorem period_formula (s : CertifiedSource) (hs : s∈sources) :
    s.arrays.period=2*Real.pi*(s.arrays.rootNum:ℝ)/4096 := by
  have h:=of_decide_eq_true (List.all_eq_true.mp registered_roots s hs)
  simp [SourceArrays.period,SourceArrays.clock,h.1,div_div_eq_mul_div]

theorem arclength_scales (s : CertifiedSource) (hs : s∈sources) :
    0<s.arrays.clock ∧ 2*Real.pi*18741/4096≤s.arrays.period ∧
      s.arrays.period≤2*Real.pi*57814/4096 ∧ s.arrays.clock*s.arrays.period=2*Real.pi := by
  obtain ⟨hd,hl,hr⟩:=of_decide_eq_true (List.all_eq_true.mp registered_roots s hs)
  have hl' : (18741:ℝ)≤s.arrays.rootNum := by exact_mod_cast hl
  have hr' : (s.arrays.rootNum:ℝ)≤57814 := by exact_mod_cast hr
  have hp : (0:ℝ)<s.arrays.rootNum := by linarith
  have hc : 0<s.arrays.clock := by simp only [SourceArrays.clock,hd,Nat.cast_ofNat];positivity
  rw [period_formula s hs]
  refine ⟨hc,?_,?_,?_⟩
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl' (by positivity)) (by positivity)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr' (by positivity)) (by positivity)
  · simp only [SourceArrays.clock,hd,Nat.cast_ofNat]
    field_simp [hp.ne']

end MigrationGeometry.NormalJacobi.Rounding.Input.SourceBatch164to226
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.SourceBatch164to226.arclength_scales
