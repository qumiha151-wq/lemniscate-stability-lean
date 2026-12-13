import Migration.ClockworkLandau

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
open PhysicalModes
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

/-- A periodic function with derivative within D of an unknown constant
has oscillation at most half a period times D. -/
theorem slope_oscillation {F : ℝ → ℝ} {D c : ℝ} (p : Function.Periodic F period)
    (h : ∀ x, ∃ v : ℝ, HasDerivAt F (v-c) x ∧ |v| ≤ D) (x y : ℝ) :
    |F x - F y| ≤ 4*D := by
  choose v hd hv using h
  have hn : 0 ≤ D := (abs_nonneg _).trans (hv 0)
  have side (a b : ℝ) : F a - F b ≤ 4*D := by
    have shifted : Function.Periodic (fun z => F (b+z)) period := by
      intro z
      dsimp only
      rw [← add_assoc,p]
    have d (z : ℝ) : HasDerivAt (fun u => F (b+u) + c*u) (v (b+z)) z := by
      apply (((hd (b+z)).comp z ((hasDerivAt_id' z).const_add b)).add
        ((hasDerivAt_id' z).const_mul c)).congr_deriv
      ring
    have le := periodic_slope_upper period_pos hn shifted d (fun z _ => hv (b+z)) (a-b)
    simp only [add_sub_cancel, add_zero] at le
    have hp : period ≤ 8 := by unfold period; linarith only [Real.pi_lt_four]
    linarith only [le,mul_le_mul_of_nonneg_left hp hn]
  exact abs_le.mpr ⟨by linarith only [side y x], side x y⟩

/-- Use a pointwise error around a zero-mean comparison to set the
constant mode in the preceding oscillation estimate. -/
private theorem mean_shift {F Z : ℝ → ℝ} {D C : ℝ}
    (cz : Continuous Z) (zero : (∫ y in (0:ℝ)..period, Z y) = 0)
    (osc : ∀ x y, |F x-F y| ≤ D) (gap : ∀ y, |F y-Z y| ≤ C) (x : ℝ) :
    |F x| ≤ D+C := by
  have pt (y : ℝ) : |F x-Z y| ≤ D+C := by
    rw [show F x-Z y = (F x-F y)+(F y-Z y) by ring]
    exact (abs_add_le ..).trans (add_le_add (osc x y) (gap y))
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=period)
    (f:=fun y => F x - Z y) (C:=D+C) (fun y _ => by rw [Real.norm_eq_abs]; exact pt y)
  rw [intervalIntegral.integral_sub intervalIntegrable_const (cz.intervalIntegrable ..),
    zero,sub_zero,intervalIntegral.integral_const,sub_zero,smul_eq_mul,Real.norm_eq_abs,
    abs_mul,abs_of_pos period_pos] at b
  apply le_of_mul_le_mul_left _ period_pos
  linarith only [b]

def rootJet (r : ℝ) (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ := iteratedDeriv n f x / r^n

private def core (r : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (integralStress f x - average (integralStress f)) / r^3

variable {f q : ℝ → ℝ} {r : ℝ}

private theorem jet_rate (sm : ContDiff ℝ ∞ f) (hr : 0 < r) (n : ℕ) (x : ℝ) :
    HasDerivAt (rootJet r f n) (r * rootJet r f (n+1) x) x := by
  apply ((diff_jet sm n x).div_const (r^n)).congr_deriv
  rw [rootJet,pow_succ]
  field_simp [hr.ne']

private theorem core_spec (sm : ContDiff ℝ ∞ f) (per : Function.Periodic f period) (hr : 0 < r) :
    Continuous (core r f) ∧ Function.Periodic (core r f) period ∧
      (∫ x in (0:ℝ)..period, core r f x) = 0 ∧
      ∀ x, HasDerivAt (core r f)
        (r*((rootJet r f 2 x)^2 - (rootJet r f 1 x)^4/2) - logRate f/r^3) x := by
  have c := integralStress_cont sm
  refine ⟨(c.sub continuous_const).div_const _,?_,?_,?_⟩
  · intro x
    have h := scalarU_periodic sm per x
    simp only [scalarU, tangentRate, periodic_jet per 1 x, periodic_jet per 2 x] at h
    unfold core
    apply congrArg (fun a : ℝ => a / r^3)
    linarith only [h]
  · unfold core
    rw [intervalIntegral.integral_div,intervalIntegral.integral_sub (c.intervalIntegrable ..)
      intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,smul_eq_mul,average,
      mul_div_cancel₀ _ period_pos.ne',sub_self,zero_div]
  · intro x
    apply (((integralStress_deriv sm x).sub_const (average (integralStress f))).div_const
      (r^3)).congr_deriv
    unfold logRate rootJet stress
    field_simp [hr.ne']

private theorem fourth_gap {v u V : ℝ} (hv : |v| ≤ V) (hu : |u| ≤ V) :
    |(v^4-u^4)/2| ≤ |v-u| * (2*V^3) := by
  have n := (abs_nonneg _).trans hv
  have e : |v+u| ≤ 2*V := (abs_add_le ..).trans ((add_le_add hv hu).trans_eq (two_mul V).symm)
  have b : |v^2+u^2| ≤ 2*V^2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ v^2+u^2),two_mul]
    simpa only [sq_abs] using add_le_add (pow_le_pow_left₀ (abs_nonneg _) hv 2)
      (pow_le_pow_left₀ (abs_nonneg _) hu 2)
  rw [show (v^4-u^4)/2 = (v-u)*((v+u)*(v^2+u^2)/2) by ring,
    abs_mul,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right
    (mul_le_mul e b (abs_nonneg _) (by positivity)) (by norm_num : (0:ℝ)≤2)).trans_eq
      (by ring)) (abs_nonneg _)

/-- Transport bound in root units. The first derivative error appears
only in a local product. The primitive itself costs the curvature error. -/
theorem transport_gap (sf : ContDiff ℝ ∞ f) (pf : Function.Periodic f period)
    (sq : ContDiff ℝ ∞ q) (pq : Function.Periodic q period) (hr : 0 < r)
    {V U W T J K ε δ : ℝ} (huv : U ≤ V)
    (hv : ∀ x, |rootJet r f 1 x| ≤ V) (hu : ∀ x, |rootJet r q 1 x| ≤ U)
    (hw : ∀ x, |rootJet r f 2 x| ≤ W) (ht : ∀ x, |rootJet r q 2 x| ≤ T)
    (hj : ∀ x, |rootJet r f 3 x| ≤ J) (hk : ∀ x, |rootJet r q 3 x| ≤ K)
    (hd : ∀ x, |rootJet r f 1 x - rootJet r q 1 x| ≤ ε)
    (he : ∀ x, |rootJet r f 2 x - rootJet r q 2 x| ≤ δ) (x : ℝ) :
    |scalarU f x/r^3 - scalarU q x/r^3| ≤
      4*r*ε*(J+K+2*V^3)+ε*(W+2*T)+U*δ := by
  let v := rootJet r f 1
  let u := rootJet r q 1
  let w := rootJet r f 2
  let t := rootJet r q 2
  let j := rootJet r f 3
  let k := rootJet r q 3
  let d := fun y => v y-u y
  let Z := fun y => core r f y-core r q y
  let F := fun y => Z y-d y*(w y+t y)
  have nv := (abs_nonneg _).trans (hv 0)
  have ne := (abs_nonneg _).trans (hd 0)
  have nu := (abs_nonneg _).trans (hu 0)
  obtain ⟨cf,periodf,zeroF,df⟩ := core_spec sf pf hr
  obtain ⟨cq,periodq,zeroQ,dq⟩ := core_spec sq pq hr
  have per : Function.Periodic F period := by
    intro y
    simp only [F,Z,d,v,u,w,t,rootJet,periodf y,periodq y,periodic_jet pf 1 y,
      periodic_jet pq 1 y,periodic_jet pf 2 y,periodic_jet pq 2 y]
  have slope (y : ℝ) : ∃ z : ℝ, HasDerivAt F (z - (logRate f/r^3-logRate q/r^3)) y ∧
      |z| ≤ r*(ε*(J+K+2*V^3)) := by
    refine ⟨-r*(d y*(j y+k y)+(v y^4-u y^4)/2),?_,?_⟩
    · apply (((df y).sub (dq y)).sub (((jet_rate sf hr 1 y).sub (jet_rate sq hr 1 y)).mul
        ((jet_rate sf hr 2 y).add (jet_rate sq hr 2 y)))).congr_deriv
      simp only [d,v,u,j,k,Pi.sub_apply,Pi.add_apply,Nat.reduceAdd]
      ring
    · rw [abs_mul,abs_neg,abs_of_pos hr,mul_add ε]
      refine mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (add_le_add ?_ ?_)) hr.le
      · rw [abs_mul]
        exact mul_le_mul (hd y) ((abs_add_le ..).trans (add_le_add (hj y) (hk y)))
          (abs_nonneg _) ne
      · exact (fourth_gap (hv y) ((hu y).trans huv)).trans
          (mul_le_mul_of_nonneg_right (hd y) (by positivity))
  have zero : (∫ y in (0:ℝ)..period, Z y) = 0 := by
    unfold Z
    rw [intervalIntegral.integral_sub (cf.intervalIntegrable ..) (cq.intervalIntegrable ..),
      zeroF,zeroQ,sub_zero]
  have gap (y : ℝ) : |F y-Z y| ≤ ε*(W+T) := by
    unfold F
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul]
    exact mul_le_mul (hd y) ((abs_add_le ..).trans (add_le_add (hw y) (ht y))) (abs_nonneg _) ne
  have b := mean_shift (Z:=Z) (cf.sub cq) zero (slope_oscillation per slope) gap x
  have id : scalarU f x/r^3 - scalarU q x/r^3 = F x + d x*t x-u x*(w x-t x) := by
    unfold F Z d v u t w rootJet core scalarU tangentRate
    field_simp [hr.ne']
    ring
  rw [id]
  have p : |d x*t x| ≤ ε*T := by
    rw [abs_mul]
    exact mul_le_mul (hd x) (ht x) (abs_nonneg _) ne
  have q' : |u x*(w x-t x)| ≤ U*δ := by
    rw [abs_mul]
    exact mul_le_mul (hu x) (he x) (abs_nonneg _) nu
  exact (abs_sub ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add b p)) q').trans_eq
    (by ring))

/-- The input to the heat estimate for the third angular derivative. -/
theorem nonlinear_bound (hr : 0 < r) {V W B : ℝ} {x : ℝ}
    (hv : |rootJet r f 1 x| ≤ V) (hw : |rootJet r f 2 x| ≤ W)
    (hb : |scalarU f x/r^3| ≤ B) :
    |phaseNonlin f x/r^4| ≤ (3/2)*V^2*W + V*B := by
  have id : phaseNonlin f x/r^4 =
      -(3/2)*(rootJet r f 1 x)^2 * rootJet r f 2 x +
        rootJet r f 1 x*(scalarU f x/r^3) := by
    unfold phaseNonlin rootJet scalarU tangentRate
    field_simp [hr.ne']
    ring
  rw [id]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<3/2), abs_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) hv 2) (by norm_num)) hw (abs_nonneg _) (by positivity)
  · rw [abs_mul]
    exact mul_le_mul hv hb (abs_nonneg _) ((abs_nonneg _).trans hv)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.slope_oscillation
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.transport_gap
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.nonlinear_bound
