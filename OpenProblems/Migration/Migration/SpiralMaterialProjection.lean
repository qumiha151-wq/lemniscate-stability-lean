import Migration.ForceLobeJet
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
open Filter Set Real
open scoped Topology
set_option backward.isDefEq.respectTransparency false
namespace MigrationGeometry.SpiralMaterial

/-- A height projection in an expanding rotating frame. -/
def height (a ω : ℝ) (f g : ℝ→ℝ) (t : ℝ) : ℝ :=
  exp (a*t)*(f t*cos (ω*t)-g t*sin (ω*t))

private theorem phase_witness {ω : ℝ} (wpos : 0<ω) (θ T : ℝ) :
    ∃t≥T,cos (ω*t)=cos θ ∧ sin (ω*t)=sin θ := by
  obtain ⟨n,hn⟩:=exists_nat_gt ((ω*T-θ)/(2*π))
  have p2 : 0<2*π := by positivity
  have ineq := (div_lt_iff₀ p2).mp hn
  refine ⟨(θ+n*(2*π))/ω,(le_div_iff₀ wpos).mpr (by linarith),?_⟩
  rw [mul_div_cancel₀ _ wpos.ne']
  exact ⟨cos_add_nat_mul_two_pi θ n,sin_add_nat_mul_two_pi θ n⟩

private theorem phase_above {a ω u v : ℝ} (ap : 0<a) (wp : 0<ω)
    {f g : ℝ→ℝ} (hf : Tendsto f atTop (𝓝 u)) (hg : Tendsto g atTop (𝓝 v))
    {θ : ℝ} (pos : 0<u*cos θ-v*sin θ) (T H : ℝ) :
    ∃t≥T,H<height a ω f g t := by
  let C:=u*cos θ-v*sin θ
  have cp : 0<C := pos
  have near : ∀ᶠ t in atTop,C/2<f t*cos θ-g t*sin θ :=
    ((hf.mul_const _).sub (hg.mul_const _)).eventually_const_lt (half_lt_self cp)
  have grow : Tendsto (fun t : ℝ=>exp (a*t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos ap).mpr tendsto_id)
  obtain ⟨B,hB⟩:=eventually_atTop.mp (near.and (grow.eventually_gt_atTop (H/(C/2))))
  obtain ⟨t,gt,ec,es⟩:=phase_witness wp θ (max B T)
  obtain ⟨h₁,h₂⟩:=hB t ((le_max_left _ _).trans gt)
  refine ⟨t,(le_max_right _ _).trans gt,?_⟩
  unfold height;rw [ec,es]
  exact ((div_lt_iff₀ (half_pos cp)).mp h₂).trans (mul_lt_mul_of_pos_left h₁ (exp_pos _))

/-- A nonzero limiting profile position in rotating coordinates gives signed
height excursions of arbitrary size after every starting time. -/
theorem both_sides_of_limit {a ω u v : ℝ} (ap : 0<a) (wp : 0<ω)
    {f g : ℝ→ℝ} (hf : Tendsto f atTop (𝓝 u)) (hg : Tendsto g atTop (𝓝 v))
    (nonzero : u≠0 ∨ v≠0) (T H : ℝ) :
    (∃t≥T,H<height a ω f g t) ∧ (∃t≥T,height a ω f g t<H) := by
  have phase (x y : ℝ) (nz : x≠0 ∨ y≠0) : ∃θ : ℝ,0<x*cos θ-y*sin θ := by
    rcases lt_trichotomy x 0 with h|h|h
    · exact ⟨π,by simpa using h⟩
    · obtain hy : y≠0 := nz.resolve_left (not_not.mpr h)
      rcases lt_or_gt_of_ne hy with hn|hp
      · exact ⟨π/2,by simpa [h] using hn⟩
      · exact ⟨-(π/2),by simpa [h] using hp⟩
    · exact ⟨0,by simpa using h⟩
  obtain ⟨θ,hθ⟩:=phase u v nonzero
  obtain ⟨φ,hφ⟩:=phase (-u) (-v) (by simpa using nonzero)
  refine ⟨phase_above ap wp hf hg hθ T H,?_⟩
  obtain ⟨t,ht,lo⟩:=phase_above ap wp hf.neg hg.neg hφ T (-H)
  exact ⟨t,ht,by unfold height at lo ⊢; linarith only [lo]⟩

end MigrationGeometry.SpiralMaterial
#print axioms MigrationGeometry.SpiralMaterial.both_sides_of_limit

