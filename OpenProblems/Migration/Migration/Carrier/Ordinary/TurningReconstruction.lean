import Migration.Carrier.Ordinary.TurningData

/-! # Closing the lifted curve and recovering its elastic velocity -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Ordinary

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  RestartDuhamel.GeometricRate
variable {h m t r s R D k E B T : ℝ} {j : ℕ} {x z : ℝ}
  {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ}


/-- The local compatibility equations need no periodicity of the angle itself. -/
structure LiftLaw (h : ℝ) (r : ℝ → ℝ) (θ : ℝ → ℝ → ℝ) : Prop where
  densityContinuous : Continuous (fun z : ℝ×ℝ => density r θ z.1 z.2)
  densityC1 : ContDiffOn ℝ 1 (fun z : ℝ×ℝ => density r θ z.1 z.2) (Ioo 0 h ×ˢ (univ : Set ℝ))
  slice : ∀ t, ContDiff ℝ ∞ (θ t)
  radiusRate : ∀ t ∈ Ioo 0 h,
    HasDerivAt r (-r t*AngleRecovery.average (AngleRecovery.stress (θ t))) t
  angleRate : ∀ t ∈ Ioo 0 h, ∀ x, HasDerivAt (fun s => θ s x) (AngleRecovery.phaseRate (θ t) x) t

theorem Pathway.frame (p : Pathway h m θ) (r : ℝ) :
    LiftLaw h (radiusFromPhase r (raised m θ)) (raised m θ) := by
  have joint := joint_one_of_partials isOpen_Ioo (raised m θ)
    (fun t => AngleRecovery.phaseRate (raised m θ t))
    (fun t => iteratedDeriv 1 (raised m θ t)) p.rhs_cont.continuousOn (p.jets 1).continuousOn
    (fun _ i => p.lift_rate i) (fun t _ x => by
      simpa only [iteratedDeriv_zero] using diff_jet (p.angular t) 0 x)
  have rc := (radial_quantities (raised m θ) r p.lift_cont (p.jets 1) (p.jets 2) (p.jets 3)).1
  refine ⟨?_, ?_, p.angular, fun t _ => p.r_rate r t, fun _ i => p.lift_rate i⟩
  · exact (Complex.continuous_ofReal.comp (rc.continuous.comp continuous_fst)).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp p.lift_cont).mul (continuous_const (y:=Complex.I))))
  · have dur : ContDiffOn ℝ 1 (fun z : ℝ×ℝ => radiusFromPhase r (raised m θ) z.1)
        (Ioo 0 h ×ˢ (univ : Set ℝ)) := (rc.comp contDiff_fst).contDiffOn
    have rz := Complex.ofRealCLM.contDiff.comp_contDiffOn dur
    have fz := Complex.ofRealCLM.contDiff.comp_contDiffOn joint
    exact rz.mul ((fz.mul (contDiffOn_const (c:=Complex.I))).cexp)

namespace LiftLaw
variable {u : ℝ → ℝ}

theorem slice_cont (S : LiftLaw h u θ) (t : ℝ) : Continuous (density u θ t) :=
  S.densityContinuous.comp (continuous_const.prodMk continuous_id)

theorem primitive (S : LiftLaw h u θ) (ht : t ∈ Ioo 0 h) (x : ℝ) :
    HasDerivAt (fun s => ∫ y in (0:ℝ)..x, density u θ s y)
      ((u t:ℂ)*AngleRecovery.velocity (θ t) x - (u t:ℂ)*AngleRecovery.velocity (θ t) 0) t := by
  let Z := fun s => ∫ y in (0:ℝ)..x, density u θ s y
  let W := fun y => (u t:ℂ)*AngleRecovery.velocity (θ t) y
  have d (L : ℂ →L[ℝ] ℝ) : HasDerivAt (fun s => L (Z s)) (L (W x-W 0)) t := by
    rw [map_sub]
    apply (primitive_time isOpen_Ioo S.densityC1 ht ((S.slice t).of_le (by decide))
      (S.radiusRate t ht) (S.angleRate t ht) L x).congr_of_eventuallyEq
    exact Eventually.of_forall fun s =>
      (L.intervalIntegral_comp_comm ((S.slice_cont s).intervalIntegrable 0 x)).symm
  have dr := (d Complex.reCLM).ofReal_comp
  have di := (d Complex.imCLM).ofReal_comp.mul_const Complex.I
  simpa only [Pi.add_def,Complex.reCLM_apply,Complex.imCLM_apply,Complex.re_add_im] using dr.add di

theorem motion (S : LiftLaw h u θ) (p : ℝ → ℂ) (ht : t ∈ Ioo 0 h)
    (base : HasDerivAt p ((u t:ℂ)*AngleRecovery.velocity (θ t) 0) t) (x : ℝ) :
    HasDerivAt (fun s => positionFromPhase p u θ s x)
      ((u t:ℂ)*AngleRecovery.velocity (θ t) x) t := by
  apply (base.add (S.primitive ht x)).congr_deriv
  abel

end LiftLaw

end

/-! ## Period displacement and closure for an integer turn -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  RestartDuhamel.GeometricRate
variable {h m t r s R D k E B T : ℝ} {j : ℕ} {x z : ℝ}
  {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ}


theorem velocity_edge {n : ℤ} (sm : ContDiff ℝ ∞ f) (per : Function.Periodic f period) :
    AngleRecovery.velocity (angle n f) period = AngleRecovery.velocity (angle n f) 0 := by
  let g := angle n f
  have c : ContDiff ℝ 4 g := (smooth_angle n sm).of_le (by decide)
  have p : integralStress g period = integralStress g 0 := by
    rw [integralStress,integralStress,intervalIntegral.integral_same,
      intervalIntegral.integral_sub ((continuous_stress c).intervalIntegrable ..)
        intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,smul_eq_mul,AngleRecovery.average]
    field_simp [PhysicalModes.period_pos.ne']
    ring
  have y : direction (g period) = direction (g 0) := by
    simpa only [zero_add,g,seam n per,direction_shift] using
      (show direction (angle n f (0+period)) = direction (angle n f 0) by
        rw [seam n per,direction_shift])
  have e (j : ℕ) : iteratedDeriv (j+1) g period = iteratedDeriv (j+1) g 0 := by
    simpa using jet_cycle n sm per j 0
  have a : iteratedDeriv 1 g period = iteratedDeriv 1 g 0 := e 0
  have b : iteratedDeriv 2 g period = iteratedDeriv 2 g 0 := e 1
  have d : iteratedDeriv 3 g period = iteratedDeriv 3 g 0 := e 2
  change AngleRecovery.velocity g period = AngleRecovery.velocity g 0
  simp only [AngleRecovery.velocity,AngleRecovery.tangentRate,AngleRecovery.normalRate,p,y,a,b,d]

theorem Pathway.displacement {n : ℤ} (p : Pathway h n θ) (r : ℝ) (ht : t ∈ Icc 0 h) :
    (∫ x in (0:ℝ)..period, density (radiusFromPhase r (raised n θ)) (raised n θ) t x) =
      ∫ x in (0:ℝ)..period, (r:ℂ)*direction (raised n θ 0 x) := by
  let X := density (radiusFromPhase r (raised n θ)) (raised n θ)
  have c : Continuous (fun s => ∫ x in (0:ℝ)..period, X s x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume)
      (f:=X) (p.frame r).densityContinuous 0 period
  have d (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt (fun z => ∫ x in (0:ℝ)..period, X z x) 0 s := by
    have e := (p.frame r).primitive (t:=s) ⟨hs.1,hs.2.trans_le ht.2⟩ period
    simpa only [raised,velocity_edge (n:=n) (p.smooth s) (p.periodic s),sub_self] using e
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 c.continuousOn d
    (intervalIntegrable_const (c:=(0:ℂ)))
  rw [intervalIntegral.integral_zero] at i
  simpa only [X,density,metric_launch] using sub_eq_zero.mp i.symm

theorem Pathway.closed_curve {n : ℤ} (p : Pathway h n θ) (r : ℝ) (b : ℝ → ℂ)
    (cl : ClosedAngle r (raised n θ 0)) (ht : t ∈ Icc 0 h) :
    Function.Periodic (positionFromPhase b (radiusFromPhase r (raised n θ)) (raised n θ) t) period := by
  have v : Function.Periodic (density (radiusFromPhase r (raised n θ)) (raised n θ) t) period :=
    fun x => by simp only [density,raised,seam n (p.periodic t),direction_shift]
  have c := (p.frame r).slice_cont t
  have e := (p.displacement r ht).trans cl
  intro x
  rw [positionFromPhase,positionFromPhase,
    v.intervalIntegral_add_eq_add 0 x (fun s u => c.intervalIntegrable s u),zero_add,e,add_zero]

end

/-! ## The physical force in the lifted frame -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  RestartDuhamel.GeometricRate
variable {h m t r s R D k E B T : ℝ} {j : ℕ} {x z : ℝ}
  {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ}

open Flow RestartTube
namespace LiftLaw
variable {u : ℝ → ℝ}

theorem reconstructed_frame (S : LiftLaw h u θ) (p : ℝ → ℂ)
    {t : ℝ} (pos : 0 < u t) (x : ℝ) :
    let γ := positionFromPhase p u θ t
    tangent γ x = direction (θ t x) ∧ AngleRecovery.normalRate (θ t) x = -(u t)^3 * force γ x := by
  let γ := positionFromPhase p u θ t
  let f := θ t
  have sm := S.slice t
  have c : Continuous (density u θ t) := S.slice_cont t
  have dx (y : ℝ) : deriv γ y = (u t:ℂ)*direction (f y) := by
    exact ((intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 y)
      c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt).const_add (p t)).deriv
  have v (y : ℝ) : speed γ y = u t := by
    rw [speed,dx,norm_mul,ProjectedAngle.unit_direction,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
  have A : AngularSlice γ (fun y => direction (f y)) (iteratedDeriv 1 f) (iteratedDeriv 2 f) (u t) := by
    refine ⟨pos,dx,fun y => ProjectedAngle.unit_direction _,fun y => direction_rate ?_,diff_jet sm 1⟩
    simpa only [iteratedDeriv_zero] using diff_jet sm 0 y
  have k := (A.components x).1
  have ks := funext (fun y => (A.components y).2)
  constructor
  · change tangent γ x = _
    rw [tangent,arcDerivative,v,dx,Complex.real_smul,Complex.ofReal_inv]
    have nz : (u t:ℂ) ≠ 0 := by exact_mod_cast pos.ne'
    exact inv_mul_cancel_left₀ nz _
  · change AngleRecovery.normalRate f x = -(u t)^3 * force γ x
    rw [AngleRecovery.normalRate,force,curvatureSecond,arcDerivative,v,k,ks,((diff_jet sm 2 x).div_const ((u t)^2)).deriv]
    simp only [smul_eq_mul]
    field_simp [pos.ne']
    ring

/-- Native time multiplies physical velocity by u⁴. Consequently the reconstructed
immersion has the free elastic normal force and the explicitly recovered tangential drift. -/
theorem reconstructed_normal_law (S : LiftLaw h u θ) (p : ℝ → ℂ)
    {t : ℝ} (ht : t ∈ Ioo 0 h) (pos : 0 < u t)
    (base : HasDerivAt p ((u t:ℂ)*AngleRecovery.velocity (θ t) 0) t) (x : ℝ) :
    let γ := positionFromPhase p u θ t
    HasDerivAt (fun s => positionFromPhase p u θ s x)
      ((u t*AngleRecovery.tangentRate (θ t) x) • tangent γ x - ((u t)^4*force γ x) • normal γ x) t := by
  obtain ⟨tan,n⟩ := reconstructed_frame S p pos x
  apply (S.motion p ht base x).congr_deriv
  simp only [AngleRecovery.velocity,normal,tan,n,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_pow]
  ring

end LiftLaw

end

end Ordinary

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Ordinary.Pathway.frame
#print axioms MigrationGeometry.Carrier.Ordinary.LiftLaw.motion
#print axioms MigrationGeometry.Carrier.Ordinary.Pathway.displacement
#print axioms MigrationGeometry.Carrier.Ordinary.Pathway.closed_curve
#print axioms MigrationGeometry.Carrier.Ordinary.LiftLaw.reconstructed_normal_law
