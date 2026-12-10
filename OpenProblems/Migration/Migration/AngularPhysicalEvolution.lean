import Migration.AngularPlaneEvolution
import Migration.MaterialContinuousClock

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open Flow PhysicalModes OneSided

/-- Reconstruct a periodic immersed evolution with the unscaled physical
free-elastic normal velocity from a regular solution of the two scalar equations. -/
theorem physical_evolution {a b : ℝ} (ab : a < b) {r : ℝ → ℝ} {θ : ℝ → ℝ → ℝ}
    (S : SmoothNative a b r θ) (positive : ∀ t ∈ Icc a b, 0 < r t)
    (baseContinuous : ContinuousOn (fun s => (r s:ℂ)*velocity (θ s) 0) (Icc a b))
    (closedAtLaunch : (∫ x in 0..period, density r θ a x) = 0) (p₀ : ℂ) :
    let H := ∫ s in a..b, (r s)^4
    0 < H ∧ ∃ (c : ℝ → ℝ) (X : ℝ → ℝ → ℂ), Continuous c ∧ c 0=a ∧ c H=b ∧ X 0 0=p₀ ∧
      (∀ t ∈ Icc 0 H, Function.Periodic (X t) period ∧ ∀ x, deriv (X t) x ≠ 0) ∧
      ∀ t ∈ Ioo 0 H, ∀ x, HasDerivAt (fun s => X s x)
        ((tangentRate (θ (c t)) x/(r (c t))^3) • tangent (X t) x - force (X t) x • normal (X t) x) t := by
  let P := projIcc a b ab.le
  let q := fun t => (r (P t).val)⁻¹
  have rc : Continuous (fun z : Icc a b => r z.val) := by
    have h := (S.densityContinuous.comp_continuous (continuous_subtype_val.prodMk (continuous_const (y:=(0:ℝ))))
      (fun z => ⟨z.property,mem_univ _⟩)).norm
    apply h.congr
    intro z
    simp [density,ProjectedAngle.unit_direction,abs_of_pos (positive _ z.property)]
  have qc : Continuous q := (rc.comp continuous_projIcc).inv₀ (fun t => (positive _ (P t).property).ne')
  have qp : ∀ t, 0<q t := fun t => inv_pos.mpr (positive _ (P t).property)
  have same (s : ℝ) (hs : s∈Icc a b) : q s = (r s)⁻¹ := by simp only [q,P,projIcc_of_mem ab.le hs]
  have H : Clock.elapsed q a b = ∫ s in a..b,(r s)^4 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ab.le] at hs
    simp [same s hs]
  obtain ⟨pos,c,cc,cs,ce,inv,rate⟩ := Clock.exists_inverse q qc qp ab
  obtain ⟨Y,start,per,move⟩ := plane_evolution S positive baseContinuous closedAtLaunch p₀
  dsimp only
  rw [←H]
  refine ⟨pos,c,fun t => Y (c t),cc,cs,ce,(congrArg (fun s => Y s 0) cs).trans start,?_,?_⟩
  · intro t ht
    obtain ⟨perY,dy⟩ := per _ (inv _ ht).1
    exact ⟨perY,fun x => (dy x).2⟩
  · intro t ht x
    obtain ⟨incl,val⟩ := inv _ (Ioo_subset_Icc_self ht)
    have int : c t ∈ Ioo a b := by
      refine ⟨lt_of_le_of_ne incl.1 ?_,lt_of_le_of_ne incl.2 ?_⟩
      · intro e
        rw [←e,Clock.elapsed,intervalIntegral.integral_same] at val
        exact ht.1.ne val
      · intro e
        rw [e] at val
        exact ht.2.ne val.symm
    apply ((move _ int x).scomp t (rate t ht)).congr_deriv
    rw [same _ incl,smul_sub,smul_smul,smul_smul]
    have nz := (positive _ incl).ne'
    congr 1 <;> congr 1 <;> field_simp [nz]

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.physical_evolution
