import Migration.ClockworkPeakBridge

/-! The radius, the small closure correction and the angular peak all use
the same row budget as the time-integrated estimate. -/

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece
open PhysicalModes GeometricRate Twin
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem Inputs.peak {p : AngularPiece} {b : Account} {i : ℕ} (u : p.Inputs b)
    (f : Fits b p.S i) (d : Datum) (s : ℝ) (hs : s ∈ Icc 0 p.S)
    (upper : p.radius d s ≤ (row i).E.cap) (cap : ‖centreDir p.f s‖ ≤ b.G)
    (peak : p.S * p.defectSize s ≤ 195*b.A) :
    p.S^2 * (p.radius d s^3 * p.localMass s) ≤
      period * (195 * (5/4) * Panel.load (453-i))^2 := by
  have h := p.mass_slice s f.small cap (u.v s hs) (u.w s hs) (u.j s hs)
  have cor := u.correction_nonneg f
  have pe := period_pos
  have sz := p.size
  have rd := p.radius_pos d s
  have cp := rd.trans_le upper
  have g := f.ng
  have dn : 0 ≤ p.defectSize s := Real.sqrt_nonneg _
  have scale : p.S * (p.defectSize s + b.correction) ≤ 195 * (b.A + p.S*b.correction) := by
    linarith only [peak, mul_nonneg sz.le cor]
  calc
    _ ≤ p.S^2 * ((row i).E.cap^3 * ((1+b.G) * (period * (p.defectSize s + b.correction)^2))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_left₀ rd.le upper 3) h (p.mass_nonneg s) (by positivity))
        (sq_nonneg _)
    _ = period * ((row i).E.cap^3 * (1+b.G)) * (p.S * (p.defectSize s + b.correction))^2 := by
      ring
    _ ≤ period * ((row i).E.cap^3 * (1+b.G)) * (195 * (b.A + p.S*b.correction))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) scale 2) (by positivity)
    _ = period * 195^2 * ((row i).E.cap^3 * (1+b.G) * (b.A+p.S*b.correction)^2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left f.fee (by positivity : 0 ≤ period * 195^2)).trans_eq
      (by ring)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open Flow PhysicalModes OneSided Quarter ExactInitial GeometricRate AngleRecovery
open AngleRecovery.Parametric AngularPiece LocalRate
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace Archive
variable {a : Archive} {b : ℕ → Account}

/-- A pointwise physical load estimate using just the angular moment
and the static degree test on the selected row. -/
theorem Funding.peak_degree (f : a.Funding b) (c : a.Checks) (small : a.Small)
    (j : ℕ) (hj : j ≤ 453) (deg : ∀ z ∈ loadS (LabelRate.h (453-j)) (a.encoded j), z.1 ≤ 80)
    (s : ℝ) (hs : s ∈ Icc 0 (a.P small j).S) :
    (a.P small j).S^2 * (a.P small j).loadMass s ≤
      period * (195 * (5/4) * Panel.load (453-j))^2 := by
  have hf (i : ℕ) (hi : i ≤ 453) (t x : ℝ) :
      (a.pieces small i).f t x =
        realVal (a.encoded i) (1-2*t/(a.pieces small i).S) x + Real.pi := by
    rw [a.angles small i hi,a.widths small i hi]
    exact a.encoded_eq hi t x
  have tests : ∀ i ≤ 453, (a.pieces small i).Inputs (b i) ∧ Fits (b i) (a.pieces small i).S i := by
    intro i hi
    obtain ⟨e,t⟩ := f.rows i hi
    rw [← a.widths small i hi] at e t
    exact ⟨e.inputs (hf i hi),t⟩
  have start : ‖centreDir (a.pieces small 453).f (a.pieces small 453).S‖ ≤ 31/10^34 := by
    rw [centreDir_initial (a.raw small),norm_neg]
    exact discarded_le_1296e36.trans (by norm_num)
  have h := c.all small
  have t := tests j hj
  have cap := (t.1.transfer t.2 _ (f.linked.means h (a.seams small) start tests j hj)
    (fun _ hu => h.upper hj hu) (fun _ hu => h.localLower hj hu) s hs).2
  have mom := (f.rows j hj).1.moment_bound
  rw [← a.widths small j hj] at mom deg
  have peak := defect_peak t.2.pos deg mom (hf j hj) s hs
  have idn : (a.P small j).loadMass s =
      (a.pieces small j).radius (right (a.pieces small) 453 j) s ^ 3 *
        (a.pieces small j).localMass s :=
    (a.pieces small j).mass_identity _ _ (offset_pos (a.pieces small) 453 j) s
  rw [idn]
  exact t.1.peak t.2 _ s hs (h.upper hj hs) cap peak

end Archive
end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Inputs.peak
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Funding.peak_degree
