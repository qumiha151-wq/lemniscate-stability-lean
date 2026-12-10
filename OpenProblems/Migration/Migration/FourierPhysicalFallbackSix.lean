import Migration.FourierSignedFallback
import Migration.FourierSharedMatrix219
import Migration.FourierVerified220to226

noncomputable section
open MeasureTheory
namespace MigrationGeometry.NormalJacobi.Rounding.Input.PhysicalFallbackSix
open SourceBatch200to226
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def index (h : Fin 6) : ℕ := if h.val<4 then 438+h.val else 442+h.val
def source (h : Fin 6) : CertifiedSource :=
  if h.val<2 then source219 else if h.val<4 then source220 else source223
def fallbackRow (h : Fin 6) : RiccatiRows.Row :=
  (RiccatiRows.rows[index h]?).getD ⟨0,0,0,0,0⟩

theorem lookups (h : Fin 6) : RiccatiRows.rows[index h]?=some (fallbackRow h) ∧
    MixedCertificate.rows[index h]?=some none ∧ (source h).row.source=(index h)/2 := by
  fin_cases h <;> exact ⟨rfl,rfl,rfl⟩

theorem membership (h : Fin 6) : source h∈SourceBatch164to226.sources := by
  exact List.mem_of_getElem? (show SourceBatch164to226.sources[(index h)/2-164]?=some (source h) by
    fin_cases h <;> rfl)

theorem weights (h : Fin 6) : ResidualWeights (source h) := by
  unfold source
  split
  · exact Shared219.weights
  · split
    · exact Source220.residual_weights
    · exact Source223.residual_weights

theorem signed_margin (h : Fin 6) :
    (-1/80:ℝ)+7/1000≤1/40-((source h).row.charge:ℝ)/MixedCertificate.scale := by
  have cap : (source h).row.charge≤30500000000 := by fin_cases h <;> decide +kernel
  have cast : ((source h).row.charge:ℝ)≤30500000000 := by exact_mod_cast cap
  norm_num [MixedCertificate.scale]
  linarith only [cast]

theorem envelope_ge_three (h : Fin 6) : 3≤RiccatiRows.EarlyFallback.envelope (fallbackRow h) := by
  have num : 3*RiccatiRows.EarlyFallback.den≤RiccatiRows.EarlyFallback.num (fallbackRow h) := by
    fin_cases h <;> decide +kernel
  unfold RiccatiRows.EarlyFallback.envelope
  apply (le_div_iff₀ (by norm_num [RiccatiRows.EarlyFallback.den,RiccatiRows.scale])).2
  exact_mod_cast num

/-- All six late universal fallback entries follow from the original signed
Fourier matrices, with a perturbation tolerance on the three curvature jets. -/
theorem envelope_bound (h : Fin 6) (t : ℝ) (K W J z d e : ℝ→ℝ)
    (ck : Continuous K) (cw : Continuous W) (cj : Continuous J)
    (near : ∀y∈Set.Icc 0 (source h).arrays.period,
      |K y-(source h).arrays.spatial .v t y|≤1/100000 ∧
      |W y-(source h).arrays.spatial .w t y|≤1/100000 ∧ |J y-(source h).arrays.spatial .j t y|≤1/100000)
    (dz : ∀y,HasDerivAt z (d y) y) (dd : ∀y,HasDerivAt d (e y) y) (ce : Continuous e)
    (pz : z (source h).arrays.period=z 0) (pd : d (source h).arrays.period=d 0) :
    (∫y in (0:ℝ)..(source h).arrays.period,squareForm 0 (K y) (W y) (J y) (z y) (d y) (e y))≤
    RiccatiRows.EarlyFallback.envelope (fallbackRow h)*∫y in (0:ℝ)..(source h).arrays.period,(z y)^2 := by
  let s:=source h
  have mem:=membership h
  have reg:=SourceBatch164to226.row_registered s mem
  have per : 0≤s.arrays.period := by unfold SourceArrays.period SourceArrays.clock;positivity
  have bounds (y) (hy : y∈Set.Icc 0 s.arrays.period) : |K y|≤7 ∧ |J y|≤8 := by
    obtain ⟨vk,_,vj⟩:=s.registered_jet_caps reg t y
    have tri (a b : ℝ) : |a|≤|a-b|+|b| := by simpa only [sub_add_cancel] using abs_add_le (a-b) b
    exact ⟨by linarith only [tri (K y) (s.arrays.spatial .v t y),(near y hy).1,vk],
      by linarith only [tri (J y) (s.arrays.spatial .j t y),(near y hy).2.2,vj]⟩
  have old:=SourceBatch164to226.perturbed_spectrum s mem (weights h) t (-1/80) (signed_margin h)
    K W J z d e ck cw cj near dz dd ce pz pd
  apply le_trans (fallback_of_signed s.arrays.period per K W J z d e ck cw cj
    (fun y hy=>(bounds y hy).1) (fun y hy=>(bounds y hy).2) dz dd ce pz pd ?_)
  · exact mul_le_mul_of_nonneg_right (envelope_ge_three h)
      (intervalIntegral.integral_nonneg_of_forall per (fun y=>sq_nonneg (z y)))
  · convert old using 1
    apply intervalIntegral.integral_congr
    intro y _
    ring

end MigrationGeometry.NormalJacobi.Rounding.Input.PhysicalFallbackSix
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.PhysicalFallbackSix.envelope_bound
