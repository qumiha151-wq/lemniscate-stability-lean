import Migration.ContinuationRealData

noncomputable section
open Set
open scoped ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open AngularReality PhysicalModes Weighted

/-- A common lifespan for all conjugate-symmetric data of bounded size. -/
private theorem uniform_conjugate {D : ℝ} (hd : 0 ≤ D) :
    ∃ h : ℝ, ∃ hh : 0 < h, ∀ d : Data, ‖d‖ ≤ D → (∀ n, conj (d (-n)) = d n) →
    ∃ x : Spectrum h, picard hh d x = x ∧
      ∀ (n : ℤ) (t : Icc (0:ℝ) h), conj (x (-n) t) = x n t := by
  let R := D + 1
  have hr : 0 ≤ R := by unfold R; positivity
  let M := (7*R^3+R^5)/2
  let K := (21*R^2+5*R^4)/2
  have hm : 0 ≤ M := by unfold M; positivity
  have hk : 0 ≤ K := by unfold K; positivity
  let C := 1 + M + K
  have hc : 1 ≤ C := by unfold C; linarith
  have hp : 0 < C := lt_of_lt_of_le zero_lt_one hc
  let s := 1/(4*C)
  have hs : 0 < s := by unfold s; positivity
  have eq : s*(4*C) = 1 := by unfold s; field_simp [hp.ne']
  have hs1 : s ≤ 1 := by nlinarith only [eq, mul_nonneg hs.le (sub_nonneg.mpr hc)]
  have small : (s^2+Real.sqrt (s^2))*C < 1 := by
    rw [Real.sqrt_sq hs.le]
    have h₂ : s^2+s ≤ 2*s := by nlinarith only [mul_nonneg hs.le (sub_nonneg.mpr hs1)]
    linarith only [eq, mul_le_mul_of_nonneg_right h₂ hp.le]
  have hh := sq_pos_of_pos hs
  refine ⟨s^2, hh, ?_⟩
  intro d hnorm hsym
  have bound {x : ℝ} (hx : x ≤ C) : (s^2+Real.sqrt (s^2))*x < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx (by positivity)) small
  have room : ‖d‖+(s^2+Real.sqrt (s^2))*M ≤ R :=
    (add_le_add hnorm (bound (show M ≤ C by unfold C; linarith)).le)
  obtain ⟨x,hx,unique⟩ := local_unique hh hr d room (bound (show K ≤ C by unfold C; linarith))
  have he : reflectData d = d := Subtype.ext (funext hsym)
  have fixed : picard hh d (reflect x) = reflect x := by
    rw [← he, ← reflect_picard, hx.2]
  have rx : reflect x = x := unique _ ⟨(reflect_norm x).le.trans hx.1, fixed⟩
  exact ⟨x, hx.2, fun n t => congrArg (fun z : Spectrum (s^2) => z n t) rx⟩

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
theorem uniform_launch {D : ℝ} (hd : 0 ≤ D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (f : ℝ → ℝ) (per : Function.Periodic f period) (sm : ContDiff ℝ ∞ f),
      ‖realData f per sm‖ ≤ D → ∃ θ : ℝ → ℝ → ℝ, PhasePath δ θ ∧ θ 0 = f := by
  obtain ⟨h, hh, solve⟩ := uniform_conjugate hd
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
  have mx := all_moments hh d x (smooth_data_moments g pg sg) fixed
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
    change _=(Real.exp (-(0:ℝ)*(n:ℝ)^4):ℂ)*d n+(1+(n:ℝ)^2:ℝ) • mode n _ 0 at e
    apply Eq.trans _ (phaseData_apply g pg (sg.of_le (by decide)) n)
    simpa only [neg_zero,zero_mul,Real.exp_zero,Complex.ofReal_one,one_mul,mode,
      intervalIntegral.integral_same,smul_zero,add_zero] using e
  refine ⟨θ, ⟨fun t => Complex.reCLM.contDiff.comp (smooth (P t)),
    fun t => (nativePhase_regular hh x realV cs t).2.2, ?_, ?_⟩, ?_⟩
  · intro j
    have c := Complex.continuous_re.comp ((jets j).comp ((cp.comp continuous_fst).prodMk continuous_snd))
    apply c.congr
    intro z
    exact (congrFun (uniform_re_jet _ (smooth (P z.1)) j) z.2).symm
  · obtain ⟨y,fy⟩ := fixed_fourth_spectrum hh d x (phaseData_fourth g pg sg) fixed
    intro t ht s
    have time := Field.strong_time_rate hh d x y fixed fy ht s
    apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t time).congr_deriv
    obtain ⟨R,smθ,_⟩ := nativePhase_regular hh x realV cs t
    have jj := Field.spatial_four_jets x y fy (P t)
    have four : iteratedDeriv 4 (reconstructedAngle x (P t))=Field.field y (P t) := by
      simp only [iteratedDeriv_succ,iteratedDeriv_zero]
      rw [show deriv (reconstructedAngle x (P t))=_ from funext (fun s => (Field.first_angle_deriv x _ s).deriv),
        show deriv (Field.field (Field.tangentRate x) (P t))=_ from funext (fun s => (Field.second_angle_deriv x _ s).deriv),
        show deriv (Field.field (Field.secondRate x) (P t))=_ from funext (fun s => (jj s).1.deriv)]
      exact funext (fun s => (jj s).2.deriv)
    exact congrArg Complex.re (spectral_phase_rate x y (P t) (θ t) smθ R four s)
  · funext s
    change (reconstructedAngle x (projIcc 0 h hh.le 0) s).re=f s
    rw [projIcc_of_mem hh.le (show (0:ℝ)∈Icc 0 h from ⟨le_rfl,hh.le⟩),initial]
    rfl

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.uniform_launch
