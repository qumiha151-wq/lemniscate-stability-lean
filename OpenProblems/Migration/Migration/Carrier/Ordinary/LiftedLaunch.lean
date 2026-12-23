import Migration.Carrier.Ordinary.AngularMoments

/-! # A common classical launch time for angles of arbitrary increment -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Ordinary

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  RestartDuhamel.AngularReality RestartDuhamel.Weighted
open scoped NNReal
variable {h m r s : ℝ} {hh : 0 < h} {x y : Spectrum h}
  {n : ℤ} {k j : ℕ} {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ}
variable {t : Icc (0:ℝ) h}

def angle (m : ℝ) (f : ℝ → ℝ) (s : ℝ) := f s + m*s

theorem smooth_angle (m : ℝ) {n : ℕ∞ω} (p : ContDiff ℝ n f) : ContDiff ℝ n (angle m f) :=
  p.add (contDiff_const.mul contDiff_id)

theorem seam (m : ℝ) (p : Function.Periodic f period) (s : ℝ) :
    angle m f (s+period) = angle m f s + m*period := by
  rw [angle,angle,p,mul_add,add_assoc]

theorem angle_d (m : ℝ) (d : Differentiable ℝ f) :
    deriv (angle m f) = fun s => deriv f s + m := by
  funext s
  have h := ((d s).hasDerivAt.add ((hasDerivAt_id' s).const_mul m)).deriv
  rw [mul_one] at h
  exact h

theorem angle_dd (m : ℝ) (d : Differentiable ℝ f) :
    iteratedDeriv 2 (angle m f) = iteratedDeriv 2 f := by
  simp only [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_zero]
  rw [angle_d m d]
  exact funext fun _ => deriv_add_const m

theorem angle_d4 (m : ℝ) (d : Differentiable ℝ f) :
    iteratedDeriv 4 (angle m f) = iteratedDeriv 4 f := by
  simp only [iteratedDeriv_succ (n := 3),iteratedDeriv_succ (n := 2)]
  rw [angle_dd m d]

theorem fields (m : ℝ) (d : ContDiff ℝ 4 f)
    (j : reconstructedAngle x t = fun s => (f s : ℂ)) :
    Field.field (tilt m x) t = (fun s => ((iteratedDeriv 1 (angle m f) s : ℝ):ℂ)) ∧
    Field.field (Field.secondRate x) t = (fun s => ((iteratedDeriv 2 (angle m f) s : ℝ):ℂ)) := by
  obtain ⟨u,v⟩ := spectral_first_two x t f d j
  have e := d.differentiable (by decide)
  rw [angle_dd m e,iteratedDeriv_one,angle_d m e]
  refine ⟨?_,v⟩
  funext s
  rw [tilt,Field.field_add,u,mean_field,iteratedDeriv_one,Complex.ofReal_add]

private theorem mean_cast (f : ℝ → ℝ) : Field.spaceMean (fun s => (f s:ℂ)) = (AngleRecovery.average f:ℂ) := by
  rw [Field.spaceMean,AngleRecovery.average,intervalIntegral.integral_ofReal,Complex.real_smul]
  push_cast
  ring

def squareRate (f : ℝ → ℝ) (s : ℝ) := (iteratedDeriv 1 f s)^2

variable (m : ℝ) (d : ContDiff ℝ ∞ f) (rep : reconstructedAngle x t = fun s => (f s:ℂ))
include d rep

theorem square_field :
    Field.field (quadratic m x) t = fun s => (squareRate (angle m f) s:ℂ) := by
  funext s
  rw [quadratic,Field.field_product,(fields m (d.of_le (by decide)) rep).1,squareRate]
  simp only [pow_two,Complex.ofReal_mul]

theorem stressModes_field :
    Field.field (stressModes m x) t = fun s => (AngleRecovery.stress (angle m f) s:ℂ) := by
  funext s
  rw [stressModes,Field.field_add,Field.field_real_smul,Field.field_product,Field.field_product,
    (fields m (d.of_le (by decide)) rep).2,square_field m d rep]
  simp only [squareRate,AngleRecovery.stress]
  push_cast
  ring

theorem unweighted_field :
    Field.field (Field.primitive (stressModes m x)) t =
      fun s => ((integralStress (angle m f) s - AngleRecovery.average (integralStress (angle m f)):ℝ):ℂ) := by
  have sm := smooth_angle m d
  have cont : Continuous (integralStress (angle m f)) := continuous_iff_continuousAt.mpr
    (fun s => (integralStress_deriv sm s).continuousAt)
  symm
  apply Field.primitive_actual
  · intro s
    rw [stressModes_field m d rep,mean_cast]
    simpa only [Complex.ofReal_sub] using
      (((integralStress_deriv sm s).sub_const
        (AngleRecovery.average (integralStress (angle m f)))).ofReal_comp)
  rw [mean_cast]
  have hz : AngleRecovery.average (fun s =>
      integralStress (angle m f) s - AngleRecovery.average (integralStress (angle m f))) = 0 := by
    unfold AngleRecovery.average
    rw [intervalIntegral.integral_sub (cont.intervalIntegrable ..) intervalIntegrable_const,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    field_simp [PhysicalModes.period_pos.ne']
    ring
  rw [hz,Complex.ofReal_zero]

theorem geometric (y : Spectrum h)
    (four : iteratedDeriv 4 (reconstructedAngle x t) = Field.field y t) (s : ℝ) :
    Field.field (forcing m x - y) t s = (AngleRecovery.phaseRate (angle m f) s : ℂ) := by
  have u : Field.field (forcing m x - y) t s = Field.field (forcing m x) t s - Field.field y t s := by
    rw [eq_sub_iff_add_eq,← Field.field_add,sub_add_cancel]
  have v : Field.field y t = fun x => ((iteratedDeriv 4 (angle m f) x:ℝ):ℂ) := by
    rw [← four,rep,angle_d4 m (d.differentiable (by decide))]
    exact cast_angular_jet (d.of_le (by decide)) le_rfl
  obtain ⟨l,r⟩ := fields m (d.of_le (by decide)) rep
  rw [u,forcing,Field.field_add,Field.field_real_smul,Field.field_product,
    Field.field_product,square_field m d rep,l,r,unweighted_field m d rep,v,
    AngleRecovery.phaseRate]
  simp only [squareRate]
  push_cast
  ring

end

/-! ## Smooth spatial data give a classical angle trajectory in every winding class -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  RestartDuhamel.AngularReality RestartDuhamel.Weighted
open scoped NNReal
variable {h m t r s : ℝ} {hh : 0 < h} {x y : Spectrum h} {d : Data}
  {n : ℤ} {k j : ℕ} {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ}

/-- The unknown is periodic. The angle used in the nonlinear law has
increment m times the parameter period. -/
structure Pathway (h m : ℝ) (θ : ℝ → ℝ → ℝ) : Prop where
  smooth : ∀ t, ContDiff ℝ ∞ (θ t)
  periodic : ∀ t, Function.Periodic (θ t) period
  joint : ∀ j, Continuous (fun z : ℝ × ℝ => iteratedDeriv j (θ z.1) z.2)
  rate : ∀ t ∈ Ioo 0 h, ∀ x, HasDerivAt (fun u => θ u x)
    (AngleRecovery.phaseRate (angle m (θ t)) x) t

private theorem uniform_re_jet (f : ℝ → ℂ) (s : ContDiff ℝ ∞ f) (j : ℕ) :
    iteratedDeriv j (fun u => (f u).re)=(fun u => (iteratedDeriv j f u).re) := by
  induction j with
  | zero => simp only [iteratedDeriv_zero]
  | succ j ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    funext u
    have smoothJet (k : ℕ) : ContDiff ℝ ∞ (iteratedDeriv k f) := by
      induction k with
      | zero => simpa using s
      | succ k step => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp step).2
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u
      (((smoothJet j).differentiable (by simp) u).hasDerivAt)).deriv

/-- The phase path lifetime is uniform on a closed data ball. -/
theorem launch (m : ℝ) {D : ℝ} (hd : 0 ≤ D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (f : ℝ → ℝ) (per : Function.Periodic f period) (sm : ContDiff ℝ ∞ f),
      ‖realData f per sm‖ ≤ D → ∃ θ : ℝ → ℝ → ℝ, Pathway δ m θ ∧ θ 0 = f := by
  obtain ⟨h, hh, solve⟩ := common_time m hd
  refine ⟨h, hh, ?_⟩
  intro f per sm bound
  let g := fun s => (f s:ℂ)
  have pg : Function.Periodic g period := fun s => congrArg Complex.ofReal (per s)
  have sg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp sm
  let d := phaseData g pg (sg.of_le (by decide))
  have rd (n : ℤ) : conj (d (-n))=d n := by
    simp only [d,phaseData_apply,Complex.real_smul,map_mul,Complex.conj_ofReal,Int.cast_neg,neg_sq]
    rw [coeff_integral,coeff_integral,Complex.real_smul,Complex.real_smul,map_mul,Complex.conj_ofReal,
      ←intervalIntegral.intervalIntegral_conj]
    congr 2
    apply intervalIntegral.integral_congr
    intro s _
    simp only [g,character,neg_neg,fourier_neg,map_mul,Complex.conj_ofReal]
  obtain ⟨x,fixed,sym⟩ := solve d bound rd
  let θ := nativePhase hh x
  let P := projIcc 0 h hh.le
  have cp : Continuous P := continuous_projIcc
  have mx := all_orders hh m d x (smooth_data_moments g pg sg) fixed
  have ma (j : ℕ) : HasMoment j (Field.angleSpectrum x) := (mx j).multiplier _ _
  obtain ⟨smooth,jets⟩ := field_jets ma
  have rep (t : Icc (0:ℝ) h) : Field.field (Field.angleSpectrum x) t=reconstructedAngle x t :=
    funext (Field.angle_field x t)
  simp only [rep] at smooth jets
  have cs := fun t => (smooth t).of_le (show (4:WithTop ℕ∞)≤∞ by decide)
  have realV := reconstructedAngle_im_zero x sym
  have initial : reconstructedAngle x ⟨0,le_rfl,hh.le⟩=g := by
    symm
    apply Field.angle_of_weighted_coeff x _ g sg.continuous pg
    intro n
    have e := congrArg (fun z : Spectrum h => z n ⟨0,le_rfl,hh.le⟩) fixed.symm
    change _=(Real.exp (-(0:ℝ)*(n:ℝ)^4):ℂ)*d n+(1+(n:ℝ)^2:ℝ) • RestartDuhamel.mode n _ 0 at e
    apply Eq.trans _ (phaseData_apply g pg (sg.of_le (by decide)) n)
    simpa only [neg_zero,zero_mul,Real.exp_zero,Complex.ofReal_one,one_mul,RestartDuhamel.mode,
      intervalIntegral.integral_same,smul_zero,add_zero] using e
  refine ⟨θ, ⟨fun t => Complex.reCLM.contDiff.comp (smooth (P t)),
    fun t => (nativePhase_regular hh x realV cs t).2.2, ?_, ?_⟩, ?_⟩
  · intro j
    have c := Complex.continuous_re.comp ((jets j).comp ((cp.comp continuous_fst).prodMk continuous_snd))
    apply c.congr
    intro z
    exact (congrFun (uniform_re_jet _ (smooth (P z.1)) j) z.2).symm
  · obtain ⟨y,fy⟩ := fourth_modes hh m d x (phaseData_fourth g pg sg) fixed
    intro t ht s
    have time := time_derivative hh m d x y fixed fy ht s
    apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t time).congr_deriv
    obtain ⟨R,_,_⟩ := nativePhase_regular hh x realV cs t
    have jj := Field.spatial_four_jets x y fy (P t)
    have four : iteratedDeriv 4 (reconstructedAngle x (P t))=Field.field y (P t) := by
      simp only [iteratedDeriv_succ,iteratedDeriv_zero]
      rw [show deriv (reconstructedAngle x (P t))=_ from funext (fun s => (Field.first_angle_deriv x _ s).deriv),
        show deriv (Field.field (Field.tangentRate x) (P t))=_ from funext (fun s => (Field.second_angle_deriv x _ s).deriv),
        show deriv (Field.field (Field.secondRate x) (P t))=_ from funext (fun s => (jj s).1.deriv)]
      exact funext (fun s => (jj s).2.deriv)
    exact congrArg Complex.re (geometric m (Complex.reCLM.contDiff.comp (smooth (P t))) R y four s)
  · funext s
    change (reconstructedAngle x (projIcc 0 h hh.le 0) s).re=f s
    rw [projIcc_of_mem hh.le (show (0:ℝ)∈Icc 0 h from ⟨le_rfl,hh.le⟩),initial]
    rfl

end

end Ordinary

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Ordinary.fields
#print axioms MigrationGeometry.Carrier.Ordinary.stressModes_field
#print axioms MigrationGeometry.Carrier.Ordinary.geometric
#print axioms MigrationGeometry.Carrier.Ordinary.launch
