import Migration.FourierLaunchError
import Migration.ReferencePositiveWindow

noncomputable section
open Set
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch
open MigrationGeometry.RestartDuhamel
open MigrationGeometry.RestartDuhamel.ExactInitial Flow PhysicalModes OneSided ProjectedAngle

theorem spatial_joint (l : List Raw) (den m : ℕ) (phase : ℝ→ℝ) (continuous : Continuous phase) :
    Continuous (fun z : ℝ×ℝ=>spatialField l den m (phase z.2) 1 z.1) := by
  have term (a : Raw) : Continuous (fun z : ℝ×ℝ=>a.derivativeTerm m (phase z.2) z.1) := by
    unfold Raw.derivativeTerm realPart
    fun_prop
  have list (v : List Raw) :
      Continuous (fun z : ℝ×ℝ=>(v.map (fun a=>a.derivativeTerm m (phase z.2) z.1)).sum) := by
    induction v with
    | nil=>exact continuous_const
    | cons a v ih=>exact (term a).add ih
  simpa only [spatialField,one_pow,one_mul] using (list l).div_const (den:ℝ)

/-- The scalar Fourier estimates and the actual flow use the same angular
coordinate. The true lifted tangent has the additional constant angle π. -/
theorem physical_from_launch {a b : ℝ} (D : ClosedMaterial a b) (ab : a<b)
    (per : D.period=PhysicalModes.period) (start : D.position a=curve)
    (R : Realization D ab (fun z=>corrected (-discarded) (initialAngle z+Real.pi)))
    (l : List Raw) (den : ℕ) (phase : ℝ→ℝ) (cont : Continuous phase) (left : phase 0=Real.pi)
    (launch : ∀x, |initialAngle x-spatialField l den 0 Real.pi 1 x|<1/10^13 ∧
      |rawSlope x-spatialField l den 1 Real.pi 1 x|<14/10^11 ∧
      |rawSecond x-spatialField l den 2 Real.pi 1 x|<33/10^8) :
    ∃ h∈Ioc 0 R.duration, ∀t∈Icc 0 h, ∀x∈Icc 0 PhysicalModes.period,
      |R.phaseAt t x-(spatialField l den 0 (phase t) 1 x+Real.pi)|<1/10^12 ∧
      |deriv (R.phaseAt t) x-spatialField l den 1 (phase t) 1 x|<1/10^9 ∧
      |deriv (deriv (R.phaseAt t)) x-spatialField l den 2 (phase t) 1 x|<1/10^6 := by
  obtain ⟨s,hs,comparison⟩:=realization_initial_window D ab per start R
  apply R.positive_jet_window (fun z=>spatialField l den 0 (phase z.2) 1 z.1+Real.pi)
    (fun z=>spatialField l den 1 (phase z.2) 1 z.1)
    (fun z=>spatialField l den 2 (phase z.2) 1 z.1)
    ((spatial_joint l den 0 phase cont).add continuous_const)
    (spatial_joint l den 1 phase cont) (spatial_joint l den 2 phase cont)
  intro x hx
  simp only [left]
  obtain ⟨v,w,j⟩:=comparison 0 ⟨le_rfl,hs.1.le⟩ x hx
  obtain ⟨v',w',j'⟩:=launch x
  have va:=abs_sub_le (R.phaseAt 0 x) (initialAngle x+Real.pi)
    (spatialField l den 0 Real.pi 1 x+Real.pi)
  rw [add_sub_add_right_eq_sub] at va
  have wa:=abs_sub_le (deriv (R.phaseAt 0) x) (rawSlope x) (spatialField l den 1 Real.pi 1 x)
  have ja:=abs_sub_le (deriv (deriv (R.phaseAt 0)) x) (rawSecond x) (spatialField l den 2 Real.pi 1 x)
  exact ⟨by linarith only [va,v,v'],by linarith only [wa,w,w'],by linarith only [ja,j,j']⟩

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.physical_from_launch
