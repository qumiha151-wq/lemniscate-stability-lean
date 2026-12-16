import PenalizedMigration.ChargeSlab

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge
open PhysicalModes AngularReality AngleRecovery
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {h : ℝ} {θ : ℝ → ℝ → ℝ}

theorem slab_angle (p : PhasePath h θ) (t : Icc (0:ℝ) h) :
    reconstructedAngle (slab p).spectrum t = fun s => (θ t s:ℂ) := by
  symm
  exact Field.angle_of_weighted_coeff _ _ _
    (Complex.continuous_ofReal.comp (p.smooth t).continuous)
    (fun s => congrArg Complex.ofReal (p.periodic t s)) (fun _ => rfl)

theorem slab_rhs (p : PhasePath h θ) (t : Icc (0:ℝ) h) (n : ℤ) :
    coeff (fun s => (phaseNonlin (θ t) s:ℂ)) n = angleRhs (slab p).spectrum n t := by
  have sm : ContDiff ℝ 4 (θ t) := (p.smooth t).of_le (by decide)
  let x := (slab p).spectrum
  obtain ⟨one,two⟩ := spectral_first_two x t (θ t) sm (slab_angle p t)
  have eq : (fun s => (phaseNonlin (θ t) s:ℂ)) = Field.field (angleRhs x) t := by
    funext s
    rw [Field.polynomial_field,one,two,spectral_primitive x t _ sm (slab_angle p t),phaseNonlin]
    push_cast
    rfl
  rw [eq]
  exact Field.coeff_field (angleRhs x) t n

theorem slab_fixed (hh : 0<h) (p : PhasePath h θ) :
    picard hh (p.datum 0) (slab p).spectrum = (slab p).spectrum := by
  apply fixed_of_strong hh _ _ (fun _ => rfl)
  intro n s hs
  have e (t : ℝ) (ht : t∈Ioo 0 h) :
      IccExtend hh.le ((slab p).spectrum n) t = p.datum t n := by
    rw [IccExtend_of_mem _ _ (Ioo_subset_Icc_self ht)]
    rfl
  have a : IccExtend hh.le (angleRhs (slab p).spectrum n) s =
      coeff (fun x => (phaseNonlin (θ s) x:ℂ)) n := by
    rw [IccExtend_of_mem _ _ (Ioo_subset_Icc_self hs)]
    exact (slab_rhs p _ n).symm
  rw [e s hs,a]
  apply (p.data_deriv n hs).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
  exact e t ht

theorem free_solve (hh : 0<h) (p : PhasePath h θ) :
    Solves hh (start (p.datum 0) 0) ((slab p).spectrum,0) := by
  have mean : meanSpec (0:Spectrum h) = 0 := (multiplierCLM h keep keep_small).map_zero
  have z (x : Spectrum h) : product 0 x = 0 := by
    change productCLM h 0 x = _
    rw [map_zero];rfl
  apply solves_of_fixed
  · change heat h (p.datum 0) + lift hh (angleRhs (slab p).spectrum +
      product (meanSpec (0:Spectrum h)) (perturbation (slab p).spectrum)) = _
    rw [mean,z,add_zero]
    exact slab_fixed hh p
  · have a : chargeForce ((slab p).spectrum,0) = 0 := by
      simp only [chargeForce,mean,z,smul_zero]
    change heatLinear h ((0:ℝ) • unitData) + liftLinear hh _ = 0
    rw [a,zero_smul,map_zero,map_zero,add_zero]

end MigrationGeometry.RestartDuhamel.Charge
#print axioms MigrationGeometry.RestartDuhamel.Charge.slab_angle
#print axioms MigrationGeometry.RestartDuhamel.Charge.slab_fixed
#print axioms MigrationGeometry.RestartDuhamel.Charge.free_solve
