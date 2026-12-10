import Migration.FourierPerturbedSpectrum
import Migration.RiccatiRoundingCertificate

noncomputable section
open MeasureTheory
namespace MigrationGeometry.NormalJacobi.Rounding

/-- A nonempty physical half-table entry has the exact ideal charge of the
registered parent source. The pairing is valid on the whole finite register. -/
theorem charge_at_half (r : Row) (hr : r∈allRows) (n : ℕ) (q : MixedCertificate.Charges)
    (half : n=2*r.source ∨ n=2*r.source+1) (data : MixedCertificate.rows[n]?=some (some q)) :
    q.ideal=r.charge := by
  have hmap : r∈allRows.zipIdx.map Prod.fst := by rw [List.zipIdx_map_fst];exact hr
  obtain ⟨⟨v,i⟩,hv,eq⟩:=List.mem_map.mp hmap
  change v=r at eq
  subst v
  have check:=List.all_eq_true.mp physical_rows.2 (r,i) hv
  have hits:= (Bool.and_eq_true_iff.mp check).2
  have mem : n∈[2*r.source,2*r.source+1] := by simpa using half
  have found:=List.all_eq_true.mp hits n mem
  simpa only [data,beq_iff_eq] using found

namespace Input.SourceBatch164to226

theorem row_registered (s : CertifiedSource) (hs : s∈sources) : s.row∈allRows := by
  have h : s.row∈sources.map CertifiedSource.row := List.mem_map_of_mem hs
  rw [table_segment] at h
  exact List.mem_of_mem_drop (List.mem_of_mem_take h)

/-- Any registered source with verified coefficient weights can use the
actual half-table charge when its tube component pays the perturbation cost. -/
theorem physical_perturbed_spectrum (s : CertifiedSource) (hs : s∈sources) (hw : ResidualWeights s)
    (n : ℕ) (q : MixedCertificate.Charges) (half : n=2*s.row.source ∨ n=2*s.row.source+1)
    (data : MixedCertificate.rows[n]?=some (some q)) (tube : 7000000000≤q.tube)
    (t : ℝ) (K W J z z₁ z₂ : ℝ→ℝ) (ck : Continuous K) (cw : Continuous W) (cj : Continuous J)
    (near : ∀y∈Set.Icc 0 s.arrays.period,
      |K y-s.arrays.spatial .v t y|≤1/100000 ∧ |W y-s.arrays.spatial .w t y|≤1/100000 ∧
      |J y-s.arrays.spatial .j t y|≤1/100000)
    (dz : ∀y,HasDerivAt z (z₁ y) y) (dz₁ : ∀y,HasDerivAt z₁ (z₂ y) y) (cz₂ : Continuous z₂)
    (pz : z s.arrays.period=z 0) (pz₁ : z₁ s.arrays.period=z₁ 0) :
    (∫y in (0:ℝ)..s.arrays.period,squareForm 0 (K y) (W y) (J y) (z y) (z₁ y) (z₂ y)+
      (1/40-(q.total:ℝ)/MixedCertificate.scale)*((z y)^2+(z₁ y)^2))≤∫y in (0:ℝ)..s.arrays.period,(z y)^2 := by
  have charge:=charge_at_half s.row (row_registered s hs) n q half data
  have cost : s.row.charge+7000000000≤q.total := by unfold MixedCertificate.Charges.total;omega
  have cost' : (s.row.charge:ℝ)+7000000000≤q.total := by exact_mod_cast cost
  apply perturbed_spectrum s hs hw t _ _ K W J z z₁ z₂ ck cw cj near dz dz₁ cz₂ pz pz₁
  norm_num [MixedCertificate.scale]
  linarith only [cost']

end Input.SourceBatch164to226
end MigrationGeometry.NormalJacobi.Rounding
#print axioms MigrationGeometry.NormalJacobi.Rounding.charge_at_half
