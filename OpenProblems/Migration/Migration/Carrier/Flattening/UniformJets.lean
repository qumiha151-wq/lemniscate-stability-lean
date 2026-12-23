import Migration.Carrier.Flattening.NonlinearLevels

/-! # Uniform bounds in all positive spatial orders by a fourth-order gain -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Flattening

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  Frequency AffineCell
variable {r t P D a b x y s : ℝ} {f : ℝ → ℝ} {θ ψ u v : ℝ → ℝ → ℝ}
  {j k : ℕ} {n : ℤ} {M L : ℤ → ℝ}

theorem mode_control (p : Eternal θ) (i : 0 ≤ t) (n : ℤ) {B : ℝ}
    (e : ∀ s ≥ 0, amp (phaseNonlin (θ s)) n ≤ B) :
    |(n:ℝ)|^4 * (amp (θ t) n - amp (θ 0) n) ≤ B := by
  let w := 1+(n:ℝ)^2
  have wp : 0 < w := by unfold w; positivity
  let F := fun s => w • coeff (liftR (phaseNonlin (θ s))) n
  have c : Continuous F := continuous_weighted_coeff (u:=fun s => phaseNonlin (θ s))
    (p t).nonlin_cont n
  have d (s : ℝ) (k : s ∈ Icc 0 t) : ‖F s‖ ≤ w*B := by
    unfold F
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos wp,circle_coeff]
    exact mul_le_mul_of_nonneg_left (e s k.1) wp.le
  have m : (n:ℝ)^4 * ‖RestartDuhamel.mode n F t‖ ≤ w*B := by
    let H := t+1
    have j : 0 < H := by unfold H; linarith
    apply le_of_mul_le_mul_left _ j
    rw [← mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg _))
    exact CartesianSlab.duhamel_mode i (lt_add_one t).le c d
  have z (s : ℝ) : ‖realData (θ s) ((p t).periodic s) ((p t).smooth s) n‖ =
      w * amp (θ s) n := by
    rw [realData_apply,norm_smul,Real.norm_eq_abs,abs_of_pos wp,circle_coeff]
    rfl
  have a : w * amp (θ t) n ≤ w * amp (θ 0) n + ‖RestartDuhamel.mode n F t‖ := by
    rw [← z,← z,(p t).data_duhamel n ⟨i,le_rfl⟩]
    apply (norm_add_le ..).trans
    apply add_le_add_left
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr i) (by positivity)))
  apply le_of_mul_le_mul_left _ wp
  rw [show |(n:ℝ)|^4 = (n:ℝ)^4 by rw [← abs_pow,abs_of_nonneg (by positivity)], mul_left_comm, mul_sub]
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr a) (by positivity)) m

theorem controlled_jet (p : Eternal θ) {j : ℕ} (hj : 0 < j) (l : Summable M)
    (w : ∀ t ≥ 0, ∀ n : ℤ, n ≠ 0 →
      |(n:ℝ)|^j * (amp (θ t) n - amp (θ 0) n) ≤ M n) (m : 0 ≤ M) :
    Envelope (fun t => iteratedDeriv j (θ t)) := by
  let z := p 0
  have s (t : ℝ) := smooth_all_jets (z.smooth t) j
  have r (t : ℝ) := periodic_jet (z.periodic t) j
  have b := (lifted (s 0) (r 0)).fast.summable_norm
  refine ⟨s,r,_,b.add l,fun t i n => ?_⟩
  change amp (iteratedDeriv j (θ t)) n ≤ amp (iteratedDeriv j (θ 0)) n + M n
  rw [amp_jet (z.smooth t) (z.periodic t),amp_jet (z.smooth 0) (z.periodic 0)]
  by_cases k : n = 0
  · simpa only [k,Int.cast_zero,abs_zero,zero_pow hj.ne',zero_mul,zero_add] using
      (show (0:ℝ) * amp (θ t) 0 ≤ 0 * amp (θ 0) 0 + M 0 by simpa using m 0)
  have q := w t i n k
  rw [mul_sub] at q
  exact sub_le_iff_le_add'.mp q

theorem lower_jet (p : Eternal θ) (a : 0 < j) (b : j ≤ k)
    (d : Envelope (fun t => iteratedDeriv k (θ t))) :
    Envelope (fun t => iteratedDeriv j (θ t)) := by
  obtain ⟨M,l,m⟩ := d.bound
  let z := p 0
  refine ⟨fun t => smooth_all_jets (z.smooth t) j,fun t => periodic_jet (z.periodic t) j,
    M,l,fun t i n => le_trans ?_ (m t i n)⟩
  rw [amp_jet (z.smooth t) (z.periodic t),amp_jet (z.smooth t) (z.periodic t)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  by_cases q : n = 0
  · rw [q,Int.cast_zero,abs_zero,zero_pow a.ne']; positivity
  exact pow_le_pow_right₀ (away q) b

end

/-! ## Duration-independent bounds in every positive derivative -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  Frequency AffineCell
variable {r t P D a b x y s : ℝ} {f : ℝ → ℝ} {θ ψ u v : ℝ → ℝ → ℝ}
  {j k : ℕ} {n : ℤ} {M L : ℤ → ℝ}

theorem first_control (p : Eternal θ) (c : Cap P r D (θ 0)) :
    Envelope (fun t => iteratedDeriv 2 (θ t)) := by
  let K := both P r D (θ 0)
  have b : 1 ≤ K := both_large
  have m (n : ℤ) (s : ℝ) (i : 0 ≤ s) : amp (phaseNonlin (θ s)) n ≤ forcingCost K := by
    obtain ⟨a,d⟩ := c.jets (p s) ⟨i,le_rfl⟩
    rw [amp,← circle_coeff]
    exact forcing_coeff ((p s).smooth s) ((p s).periodic s) b a d n
  have w := (Real.summable_one_div_int_pow (p:=2)).mpr (by decide)
  apply controlled_jet p (by decide) (w.mul_left (forcingCost K))
  · intro t i n h
    have v := mode_control p i n (m n)
    have y : 0 < (n:ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast h)
    rw [← mul_div_assoc,mul_one,le_div_iff₀ y]
    exact le_trans (le_of_eq (by rw [← abs_pow,abs_of_nonneg (sq_nonneg _),← abs_pow,abs_of_nonneg (by positivity)]; ring)) v
  intro n
  exact mul_nonneg (forcingCost_nonneg b) (by positivity)

theorem gain (p : Eternal θ) (a : Envelope (fun t => phaseNonlin (θ t)))
    (b : Envelope (fun t => iteratedDeriv j (phaseNonlin (θ t)))) :
    Envelope (fun t => iteratedDeriv (j+4) (θ t)) := by
  obtain ⟨M,l,d⟩ := b.bound
  apply controlled_jet p (by omega) l _ (fun n => (norm_nonneg _).trans (d 0 le_rfl n))
  intro t i n q
  have y := pow_pos (zero_lt_one.trans_le (away q)) j
  have h (s : ℝ) (k : 0 ≤ s) : amp (phaseNonlin (θ s)) n ≤ M n / |(n:ℝ)|^j := by
    rw [le_div_iff₀ y,mul_comm,← amp_jet (a.smooth s) (a.cycle s)]
    exact d s k n
  have w := mode_control p i n h
  rw [le_div_iff₀ y] at w
  rw [pow_add,mul_assoc,mul_comm]
  exact w

theorem all_grades (p : Eternal θ) (c : Cap P r D (θ 0)) (j : ℕ) : grades (j+1) θ := by
  induction j with
  | zero =>
    intro k l
    simp only [iteratedDeriv_one,← iteratedDeriv_succ']
    exact lower_jet p (j:=k+1) (by omega) (by omega) (first_control p c)
  | succ j ih =>
    have u := forcing_levels ih
    have w := gain p u.base (u j le_rfl)
    intro k l
    simp only [iteratedDeriv_one,← iteratedDeriv_succ']
    exact lower_jet p (j:=k+1) (by omega) (by omega) w

/-- Uniform bounds in all positive spatial orders, independent of duration.
The angle itself may be shifted by an additive multiple of 2π. -/
theorem spatial_bounds (p : Eternal θ) (b : Basin P r (θ 0)) (j : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ t ≥ 0, ∀ x, ‖iteratedDeriv (j+1) (θ t) x‖ ≤ C := by
  obtain ⟨D,c⟩ := b.cap
  have a := all_grades p c j j (Nat.le_succ j)
  simpa only [iteratedDeriv_one,← iteratedDeriv_succ'] using a.uniform

end

end Flattening

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Flattening.mode_control
#print axioms MigrationGeometry.Carrier.Flattening.controlled_jet
#print axioms MigrationGeometry.Carrier.Flattening.first_control
#print axioms MigrationGeometry.Carrier.Flattening.gain
#print axioms MigrationGeometry.Carrier.Flattening.all_grades
#print axioms MigrationGeometry.Carrier.Flattening.spatial_bounds
