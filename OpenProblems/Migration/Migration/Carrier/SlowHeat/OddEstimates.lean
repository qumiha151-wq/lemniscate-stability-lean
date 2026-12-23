import Migration.Carrier.SlowHeat.SheetGap

/-! # Slope, regularized quotient and first-harmonic estimates on the closed past -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace SlowHeat

section
open Finset
variable {i j m : ℕ} {q t r D e : ℝ}
namespace Band
variable (B : Band)

theorem amp_growth (h : r≤t) (i : ℕ) : B.amp r i ≤ B.amp t i :=
  mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (rate_nonneg _))) (B.nonneg _)

theorem d_mono (p : 0≤D) (e : ℝ) : Monotone (B.d e D) := by
  intro r t h
  rw [B.thickness,B.thickness]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (B.amp_growth h i) (mode_pos _).le)
    (div_nonneg p B.L_pos.le))

theorem d_upper (p : 0≤D) (e : ℝ) (h : t≤0) : B.d e D t ≤ e+D :=
  (B.d_mono p e h).trans_eq (B.tip e D)

theorem envelope {w : ℕ → ℝ} (p : 0≤D) (h : t≤0) {M : ℝ} (k : 0≤M)
    (b : ∀ i ∈ range B.m, |w i| ≤ M * mode i) :
    |D/B.L * ∑ i ∈ range B.m, w i * B.amp t i| ≤ M*D := by
  have z := div_nonneg p B.L_pos.le
  rw [abs_mul,abs_of_nonneg z]
  have u : |∑ i ∈ range B.m, w i * B.amp t i| ≤ M*B.L := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [L,mul_sum]
    apply sum_le_sum
    intro i a
    rw [abs_mul,abs_of_nonneg (B.amp_nonneg _ _),←mul_assoc]
    exact mul_le_mul (b i a) (B.amp_le h _) (B.amp_nonneg _ _) (mul_nonneg k (mode_pos i).le)
  apply (mul_le_mul_of_nonneg_left u z).trans_eq
  rw [mul_left_comm,div_mul_cancel₀ _ B.L_pos.ne']

theorem Z_size (p : 0≤D) (h : t≤0) (e q : ℝ) : |B.Z e D t q - e*cos q| ≤ D := by
  rw [Z,add_sub_cancel_left]
  have u := B.envelope (w:=fun i => mode i*cos (mode i*q)) p h zero_le_one
    (fun i _ => by
      rw [abs_mul,abs_of_pos (mode_pos _),one_mul]
      exact mul_le_of_le_one_right (mode_pos _).le (abs_cos_le_one _))
  simp only [mul_right_comm (mode _) (cos _),one_mul] at u
  exact u

theorem Zq_size (p : 0≤D) (h : t≤0) (e q : ℝ) :
    |B.Zq e D t q + e*sin q| ≤ 2*B.m*D := by
  rw [Zq,show ∀ x y : ℝ, -x-y+x = -y by intros; ring,abs_neg]
  have u := B.envelope (w:=fun i => mode i^2*sin (mode i*q)) p h
    (by positivity : 0≤2*(B.m:ℝ)) (fun i a => by
      rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
      apply (mul_le_of_le_one_right (sq_nonneg _) (abs_sin_le_one _)).trans
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (mode_bound a) (mode_pos _).le)
  simp only [mul_right_comm (mode _^2) (sin _)] at u
  exact u

end Band

end

/-! ## The apparent singularity in the slope and the time derivative cost -/

section
open Finset
variable {i j m : ℕ} {q t r D e : ℝ}

theorem cos_step (i : ℕ) (q : ℝ) :
    |cos (mode i*q) - cos q| ≤ 2*i * |sin q| := by
  induction i with
  | zero => simp [mode]
  | succ i ih =>
    have a := two_mul_sin_mul_sin (2*((i:ℝ)+1)*q) q
    rw [show 2*((i:ℝ)+1)*q-q=mode i*q by unfold mode; ring,
      show 2*((i:ℝ)+1)*q+q=mode (i+1)*q by unfold mode; push_cast; ring] at a
    apply (abs_sub_le _ (cos (mode i*q)) _).trans
    rw [abs_sub_comm _ (cos (mode i*q)),←a,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      Nat.cast_succ]
    linarith only [ih,mul_le_mul_of_nonneg_right (abs_sin_le_one (2*((i:ℝ)+1)*q)) (abs_nonneg (sin q))]

theorem rate_bound (h : i ∈ range m) : rate i ≤ (2*(m:ℝ))^2 :=
  (sub_le_self _ zero_le_one).trans (pow_le_pow_left₀ (mode_pos _).le (mode_bound h) _)

namespace Band
variable (B : Band)

theorem slope_difference (p : 0≤D) (h : t≤0) (e q : ℝ) :
    |B.Z e D t q - B.d e D t*cos q| ≤ 2*B.m*D * |sin q| := by
  have u := B.envelope (w:=fun i => mode i*(cos (mode i*q) - cos q)) p h
    (by positivity : 0≤2*(B.m:ℝ) * |sin q|) (fun i a => by
      rw [abs_mul,abs_of_pos (mode_pos _),mul_comm (mode i)]
      have w : (i:ℝ)≤B.m := by exact_mod_cast (Finset.mem_range.mp a).le
      apply mul_le_mul_of_nonneg_right _ (mode_pos _).le
      exact (cos_step i q).trans (by gcongr))
  have w (i : ℕ) : mode i*(cos (mode i*q) - cos q)*B.amp t i =
      mode i*B.amp t i*cos (mode i*q) - mode i*B.amp t i*cos q := by ring
  simp only [w,Finset.sum_sub_distrib,←sum_mul] at u
  rw [Z,B.thickness,add_mul,add_sub_add_left_eq_sub,mul_assoc,←mul_sub,
    mul_right_comm (2*(B.m:ℝ))]
  exact u

theorem slope_ratio (p : 0≤D) (h : t≤0) (e q : ℝ) :
    |(B.Z e D t q - B.d e D t*cos q) / sin q| ≤ 2*B.m*D := by
  by_cases a : sin q=0
  · rw [a,div_zero,abs_zero]; positivity
  rw [abs_div,div_le_iff₀ (abs_pos.mpr a)]
  exact B.slope_difference p h e q

theorem Z_t (e D t q : ℝ) :
    HasDerivAt (fun u => B.Z e D u q)
      (D/B.L * ∑ i ∈ range B.m, (rate i * cos (mode i*q) * mode i) * B.amp t i) t := by
  apply HasDerivAt.const_add
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum (A:=fun i u => mode i * B.amp u i * cos (mode i*q))
  intro i _
  have r := ((hasDerivAt_id' t).const_mul (rate i)).exp
  apply (((r.const_mul (B.a i)).const_mul (mode i)).mul_const _).congr_deriv
  unfold amp
  ring

theorem slope_time_bound (p : 0≤D) (h : t≤0) (e q : ℝ) :
    |deriv (fun u => B.Z e D u q) t| ≤ (2*(B.m:ℝ))^2*D := by
  rw [(B.Z_t _ _ _ _).deriv]
  apply B.envelope p h (sq_nonneg _)
  intro i hi
  rw [abs_mul,abs_mul,abs_of_nonneg (rate_nonneg _),abs_of_pos (mode_pos _)]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (rate_nonneg _) (abs_cos_le_one _)).trans (rate_bound hi))
    (mode_pos _).le

end Band

end

/-! ## Removing the first harmonic and identifying the limiting thickness -/

section
open Finset
variable {i j m : ℕ} {q t r D e : ℝ}
namespace Band
variable (B : Band)

def limit (e D : ℝ) := e + D/B.L

theorem limit_small (p : 0≤D) (e : ℝ) :
    e ≤ B.limit e D ∧ B.limit e D ≤ e + 4*D/(B.m:ℝ)^2 := by
  have m := B.pos
  refine ⟨le_add_of_nonneg_right (div_nonneg p B.L_pos.le),add_le_add le_rfl ?_⟩
  rw [div_le_div_iff₀ B.L_pos (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left B.L_lower p]

theorem without_first {w : ℕ → ℝ} (p : 0≤D) (h : t≤0) {M : ℝ} (k : 0≤M)
    (b : ∀ i ∈ range B.m, |w i| ≤ M * mode i) :
    |D/B.L * ∑ i ∈ range B.m, w i * B.amp t i - D/B.L * w 0| ≤ M*D*exp (8*t) := by
  let z := fun i => if i=0 then (1:ℝ) else 0
  have v (i : ℕ) : |exp (rate i*t)-z i| ≤ exp (8*t) := by
    by_cases a : i=0
    · simp [z,a,rate_zero,(exp_pos _).le]
    rw [show z i = 0 from if_neg a,sub_zero,abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_right (rate_gap (Nat.pos_of_ne_zero a)) h)
  have r := B.envelope (w:=fun i => w i * (exp (rate i*t) - z i)) p (le_refl 0)
    (mul_nonneg k (exp_pos (8*t)).le) (fun i hi => by
      rw [abs_mul,mul_right_comm M]
      exact mul_le_mul (b i hi) (v _) (abs_nonneg _) (mul_nonneg k (mode_pos i).le))
  have f (i : ℕ) : w i * (exp (rate i*t)-z i) * B.amp 0 i =
      w i * B.amp t i - w i*B.a i*z i := by
    simp only [amp,mul_zero,exp_zero]
    ring
  have a : ∑ i ∈ range B.m, w i*B.a i*z i = w 0 := by
    rw [sum_eq_single 0]
    · simp [z,B.first]
    · intro i _ hi
      simp [z,hi]
    · exact fun hh => (hh (Finset.mem_range.mpr B.pos)).elim
  simp only [f,Finset.sum_sub_distrib,a] at r
  rw [mul_sub] at r
  rw [mul_right_comm M]
  exact r

theorem d_decay (p : 0≤D) (h : t≤0) (e : ℝ) :
    |B.d e D t - B.limit e D| ≤ D*exp (8*t) := by
  have a := B.without_first (w:=mode) p h zero_le_one
    (fun i _ => by rw [abs_of_pos (mode_pos i),one_mul])
  rw [B.thickness,limit,add_sub_add_left_eq_sub]
  simpa only [show mode 0=1 by norm_num [mode],mul_one,one_mul] using a

theorem d_limit (p : 0≤D) (e : ℝ) : Tendsto (B.d e D) atBot (𝓝 (B.limit e D)) := by
  have u : Tendsto (fun t : ℝ => D*exp (8*t)) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot
      (by norm_num : (0:ℝ)<8))).const_mul D
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => dist_nonneg)
    ((eventually_le_atBot (0:ℝ)).mono fun _ a => by rw [Real.dist_eq]; exact B.d_decay p a e) u)

end Band

end

end SlowHeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.SlowHeat.Band.Zq_size
#print axioms MigrationGeometry.Carrier.SlowHeat.Band.d_upper
#print axioms MigrationGeometry.Carrier.SlowHeat.Band.slope_ratio
#print axioms MigrationGeometry.Carrier.SlowHeat.Band.slope_time_bound
#print axioms MigrationGeometry.Carrier.SlowHeat.Band.without_first
#print axioms MigrationGeometry.Carrier.SlowHeat.Band.d_limit
