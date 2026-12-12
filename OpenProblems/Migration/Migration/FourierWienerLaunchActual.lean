import Migration.FourierLaunchFourthActual
import Migration.FourierWienerLaunchBudget
import Migration.AngularRealLaw

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial
open Flow PhysicalModes MaterialGauge OneSided ProjectedAngle

def launchCorrection {a b : ℝ} (D : ClosedMaterial a b) (ab : a<b) (x : ℝ) :=
  launchPhase D ab x-(Real.pi+initialAngle x)

private theorem corrected_smooth {g : ℂ} (sm : ‖g‖<1) : ContDiff ℝ ∞ (corrected g) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  have zin : ContDiff ℝ ∞ (fun p:ℝ=>(↑(-p):ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_id.neg
  have z : ContDiff ℝ ∞ (ProjectedAngle.residual g) :=
    contDiff_const.sub (contDiff_const.mul ((zin.mul contDiff_const).cexp))
  have l := ((Complex.contDiffAt_log (n:=∞) (Or.inl (residual_pos sm p))).restrict_scalars ℝ).comp p z.contDiffAt
  have i := Complex.imCLM.contDiff.contDiffAt.comp p l
  change ContDiffAt ℝ ∞ (fun y=>(Complex.log (ProjectedAngle.residual g y)).im) p at i
  change ContDiffAt ℝ ∞ (fun y=>y+(ProjectedAngle.residual g y).arg) p
  simpa only [id_eq,Complex.log_im] using (contDiffAt_id.add i)

theorem launch_regular_periodic {a b : ℝ} (D : ClosedMaterial a b) (ab : a<b)
    (per : D.period=PhysicalModes.period) :
    ContDiff ℝ 4 (launchPhase D ab) ∧ Function.Periodic (launchPhase D ab) PhysicalModes.period := by
  have label : ContDiff ℝ ∞ (launchLabel D ab) := joint_smooth_space_slice
    (uniformLabel_smooth (folded D ab.le) PhysicalModes.period) (mem_univ 0)
  have raw : ContDiff ℝ ∞ initialAngle := raw_smooth referenceModes
  have ph := (corrected_smooth negative_mean_small).comp ((raw.comp label).add (contDiff_const (c:=Real.pi)))
  refine ⟨ph.of_le (m:=4) (by decide),?_⟩
  intro x
  unfold launchPhase
  rw [uniformLabel_period (folded D ab.le) (mem_univ 0) PhysicalModes.period_pos]
  change corrected _ (initialAngle (_+D.period)+Real.pi)=_
  rw [per,show Function.Periodic initialAngle PhysicalModes.period from raw_periodic referenceModes]

private theorem second_coeff {f : ℝ→ℂ} (per : Function.Periodic f PhysicalModes.period)
    (hf : ContDiff ℝ 4 f) (n : ℤ) :
    coeff (iteratedDeriv 2 f) n=Complex.I*(n:ℂ)*(Complex.I*(n:ℂ)*coeff f n) := by
  have edge (j : ℕ) : iteratedDeriv j f PhysicalModes.period=iteratedDeriv j f 0 := by
    simpa only [zero_add] using periodic_iterated per j 0
  have step (j : ℕ) (hj : j<4) (x : ℝ) :
      HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j+1) f x) x := by
    rw [iteratedDeriv_succ]
    exact (hf.differentiable_iteratedDeriv j (by exact_mod_cast hj) x).hasDerivAt
  rw [coeff_space n (edge 1) (step 1 (by decide)) (hf.continuous_iteratedDeriv 2 (by norm_num)),
    coeff_space n (edge 0) (step 0 (by decide)) (hf.continuous_iteratedDeriv 1 (by norm_num)),iteratedDeriv_zero]

/-- The effect of closing the actual 500-mode immersion and changing its arclength
parameter on the weighted angular Fourier initial data. The added angle π is retained. -/
theorem launch_correction_wiener {a b : ℝ} (D : ClosedMaterial a b) (ab : a<b)
    (per : D.period=PhysicalModes.period) (start : D.position a=curve) :
    let q := fun n=>‖coeff (fun x=>(launchCorrection D ab x:ℂ)) n‖
    Summable (fun n:ℤ=>QuarterHeat.weight 2048 n*q n) ∧
      (∑' n:ℤ,QuarterHeat.weight 2048 n*q n)≤2/(10:ℝ)^10 := by
  let d := launchCorrection D ab
  have ⟨sm,pp⟩:=launch_regular_periodic D ab per
  have raw : ContDiff ℝ 4 initialAngle := (raw_smooth referenceModes).of_le (m:=4) (by decide)
  have sd : ContDiff ℝ 4 d := sm.sub (contDiff_const.add raw)
  have pd : Function.Periodic d PhysicalModes.period := by
    intro x
    change launchPhase D ab (x+period)-(Real.pi+initialAngle (x+period))=_
    rw [pp x,show initialAngle (x+period)=initialAngle x from raw_periodic referenceModes x]
    rfl
  let f := fun x=>(d x:ℂ)
  have cf : ContDiff ℝ 4 f := Complex.ofRealCLM.contDiff.comp sd
  have pf : Function.Periodic f PhysicalModes.period := fun x=>congrArg Complex.ofReal (pd x)
  have jets (k : ℕ) (hp : 0<k) (hk : k≤4) (x : ℝ) :
      iteratedDeriv k d x=iteratedDeriv k (launchPhase D ab) x-iteratedDeriv k initialAngle x := by
    change iteratedDeriv k (launchPhase D ab-(fun s=>Real.pi+initialAngle s)) x=_
    have sk : ContDiff ℝ k (launchPhase D ab) := sm.of_le (by exact_mod_cast hk)
    have rk : ContDiff ℝ k (fun s=>Real.pi+initialAngle s) :=
      contDiff_const.add (raw.of_le (by exact_mod_cast hk))
    rw [iteratedDeriv_sub sk.contDiffAt rk.contDiffAt,iteratedDeriv_const_add hp]
  have h0 (x : ℝ) (hx : x∈Icc 0 PhysicalModes.period) : ‖f x‖≤3/(10:ℝ)^29 := by
    change ‖((launchPhase D ab x-(Real.pi+initialAngle x):ℝ):ℂ)‖≤_
    rw [Complex.norm_real,Real.norm_eq_abs,add_comm Real.pi]
    exact (launch_phase_bounds D ab per start hx).1
  have h2 (x : ℝ) (hx : x∈Icc 0 PhysicalModes.period) :
      ‖iteratedDeriv 2 f x‖≤1/(10:ℝ)^23 := by
    rw [AngleRecovery.cast_angular_jet sd (by decide : 2≤4)]
    simp only [Complex.norm_real,Real.norm_eq_abs,jets 2 (by decide) (by decide)]
    simpa only [show (2:ℕ)=0+1+1 by decide,iteratedDeriv_succ,iteratedDeriv_zero] using
      launch_phase_second_error D ab per start hx
  have fourth (x : ℝ) : iteratedDeriv 4 initialAngle x=rawFourth x := by
    rw [show (4:ℕ)=0+1+1+1+1 by decide,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_succ,
      iteratedDeriv_succ,iteratedDeriv_zero,show deriv initialAngle=rawSlope from funext (fun s=>(angle_deriv s).deriv),
      show deriv rawSlope=rawSecond from funext (fun s=>(slope_deriv s).deriv),
      show deriv rawSecond=rawThird from funext (fun s=>(second_deriv s).deriv),(third_deriv x).deriv]
  have h4 (x : ℝ) (_hx : x∈Icc 0 PhysicalModes.period) :
      ‖iteratedDeriv 4 f x‖≤2*(10:ℝ)^13 := by
    rw [AngleRecovery.cast_angular_jet sd (by decide : 4≤4)]
    simp only [Complex.norm_real,Real.norm_eq_abs,jets 4 (by decide) (by decide),fourth]
    exact (abs_sub _ _).trans ((add_le_add (launch_fourth_bound D ab per start x) (fourth_bound x)).trans (by norm_num))
  apply QuarterHeat.weighted_integer (fun n=>‖coeff f n‖) (fun _=>norm_nonneg _) (coeff_bound h0)
  · intro n
    have b:=coeff_bound h2 n
    rw [second_coeff pf cf] at b
    simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_intCast] at b
    rw [←mul_assoc,←sq,←abs_pow,abs_of_nonneg (sq_nonneg _)] at b
    exact b
  · intro n
    have b:=coeff_bound h4 n
    rw [coeff_iterated_four pf cf,norm_mul,norm_pow,Complex.norm_intCast,←abs_pow,
      abs_of_nonneg (by positivity : 0≤(n:ℝ)^4)] at b
    exact b

end MigrationGeometry.RestartDuhamel.ExactInitial
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.launch_correction_wiener
