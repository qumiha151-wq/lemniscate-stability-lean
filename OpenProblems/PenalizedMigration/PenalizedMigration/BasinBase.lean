import PenalizedMigration.BasinFamily
import PenalizedMigration.BasinWindow
import PenalizedMigration.BasinCenter

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge.Basin
open PhysicalModes AngularReality AngleRecovery Parametric GeometricRate
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {h : ℝ} {θ : ℝ → ℝ → ℝ}

theorem free_view (hh : 0<h) (p : PhasePath h θ) (b : ℂ) (r : ℝ)
    {t : ℝ} (ht : t∈Icc 0 h) :
    screen hh b r (solve hh (start (p.datum 0) 0)) t = nativeX b r θ t := by
  let d := p.datum 0
  obtain ⟨m,cm,near,go⟩ := small_launch hh d ⟨_,free_solve hh p⟩
  let z := fun a => solve hh (start d (m a))
  let A := fun a => nativePhase hh (z a).1
  let M := fun a => amount hh (z a)
  obtain ⟨q,ini,_⟩ := family hh (θ 0) (p.periodic 0) (p.smooth 0) cm near go
  have q' : Deformation h (A 0) A M := q
  have e : m 0 = 0 := near.self_of_nhds
  have zero : z 0 = ((slab p).spectrum,0) := by
    unfold z
    rw [e]
    exact (free_solve hh p).eq
  have same : Deformation h θ A M := by
    refine ⟨q'.phase,q'.coeff,?_,fun a => (q'.start a).trans ini,
      q'.parameter,q'.smooth,q'.periodic,q'.flow⟩
    intro s hs
    refine ⟨?_,(q'.free s hs).2⟩
    funext x
    change (reconstructedAngle (z 0).1 (projIcc 0 h hh.le s) x).re = θ s x
    rw [zero,projIcc_of_mem hh.le hs,slab_angle]
    rfl
  have eq := (reconstruct same b r 0 ht).trans (plane_free same b r ht)
  have b0 : z 0 = solve hh (start (p.datum 0) 0) := by
    unfold z
    rw [e]
  rw [←b0]
  exact eq

theorem reference (hh : 0<h) (p : PhasePath h θ)
    {γ : ℝ → ℂ} {r : ℝ}
    (v : ∀ x, HasDerivAt γ ((r:ℂ)*direction (θ 0 x)) x)
    (hi : ∀ x, 0 < (γ x).im)
    (lo : ∀ x, (nativeX (γ 0) r θ h x).im < 0) :
    good hh (γ 0,r,p.datum 0) 0 := by
  refine ⟨⟨_,free_solve hh p⟩,?_⟩
  have zero : nativeX (γ 0) r θ 0 = γ := by
    obtain ⟨A,M,q⟩ := deform hh p
    exact (plane_free q (γ 0) r (left_mem_Icc.mpr hh.le)).symm.trans (same_start q r 0 v)
  intro x _
  change 0 < (screen hh (γ 0) r (solve hh (start (p.datum 0) 0)) 0 x).im ∧
    (screen hh (γ 0) r (solve hh (start (p.datum 0) 0)) h x).im < 0
  rw [free_view hh p _ _ (left_mem_Icc.mpr hh.le),zero,
    free_view hh p _ _ (right_mem_Icc.mpr hh.le)]
  exact ⟨hi x,lo x⟩

end MigrationGeometry.RestartDuhamel.Charge.Basin
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.free_view
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.reference
