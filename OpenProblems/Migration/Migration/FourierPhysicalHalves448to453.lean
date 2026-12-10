import Migration.FourierPerturbedSpectrum

noncomputable section
open MeasureTheory
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Physical448to453
open SourceBatch200to226
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def source (h : Fin 6) : CertifiedSource :=
  if h.val<2 then source224 else if h.val<4 then source225 else source226

def charge (h : Fin 6) : MixedCertificate.Charges :=
  match MixedCertificate.rows[448+h.val]? with
  | some (some q) => q
  | _ => ⟨0,0,0,0⟩

theorem lookup (h : Fin 6) :
    MixedCertificate.rows[448+h.val]?=some (some (charge h)) := by fin_cases h <;> rfl

theorem charges_checked (h : Fin 6) :
    (source h).row.source=(448+h.val)/2 ∧ (charge h).ideal=(source h).row.charge ∧
    7000000000≤(charge h).tube ∧ (source h).row.charge+7000000000≤(charge h).total ∧
    (charge h).total≤16266790663 := by fin_cases h <;> decide +kernel

theorem verified (h : Fin 6) : source h∈Verified224to226.verified := by
  rw [Verified224to226.verified_list]
  by_cases a : h.val<2
  · simp [source,a]
  · by_cases b : h.val<4 <;> simp [source,a,b]

theorem charged_gap (h : Fin 6) :
    (8733209337:ℝ)/10^12 ≤ 1/40-((charge h).total:ℝ)/MixedCertificate.scale := by
  have bound : ((charge h).total:ℝ)≤16266790663 := by exact_mod_cast (charges_checked h).2.2.2.2
  norm_num [MixedCertificate.scale]
  linarith only [bound]

/-- The comparison curvature uses the original physical half-interval charge
including all four cost terms, and the source's own arclength period. -/
theorem periodic_bound (h : Fin 6) (t : ℝ) (K W J z z₁ z₂ : ℝ→ℝ)
    (ck : Continuous K) (cw : Continuous W) (cj : Continuous J)
    (near : ∀y∈Set.Icc 0 (source h).arrays.period,
      |K y-(source h).arrays.spatial .v t y|≤1/100000 ∧
      |W y-(source h).arrays.spatial .w t y|≤1/100000 ∧
      |J y-(source h).arrays.spatial .j t y|≤1/100000)
    (dz : ∀y,HasDerivAt z (z₁ y) y) (dz₁ : ∀y,HasDerivAt z₁ (z₂ y) y) (cz₂ : Continuous z₂)
    (pz : z (source h).arrays.period=z 0) (pz₁ : z₁ (source h).arrays.period=z₁ 0) :
    (∫y in (0:ℝ)..(source h).arrays.period,squareForm 0 (K y) (W y) (J y) (z y) (z₁ y) (z₂ y)+
      (1/40-((charge h).total:ℝ)/MixedCertificate.scale)*((z y)^2+(z₁ y)^2))
        ≤∫y in (0:ℝ)..(source h).arrays.period,(z y)^2 := by
  have hv:=verified h
  have old : source h∈SourceBatch170to226.sources := List.mem_of_mem_drop
    (show source h∈SourceBatch170to226.sources.drop _ from hv)
  have hall : source h∈SourceBatch164to226.sources := List.mem_append.mpr (Or.inr old)
  have cost : ((source h).row.charge:ℝ)+7000000000≤(charge h).total := by
    exact_mod_cast (charges_checked h).2.2.2.1
  apply SourceBatch164to226.perturbed_spectrum (source h) hall (Verified224to226.weights _ hv)
    t _ _ K W J z z₁ z₂ ck cw cj near dz dz₁ cz₂ pz pz₁
  norm_num [MixedCertificate.scale]
  linarith

end MigrationGeometry.NormalJacobi.Rounding.Input.Physical448to453
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Physical448to453.periodic_bound
