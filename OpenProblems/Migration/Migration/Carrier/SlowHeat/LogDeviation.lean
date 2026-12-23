import Migration.Carrier.SlowHeat.LogThickness

/-! # An absolute integral bound for the log thickness and its common limit at both ends -/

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
open TimeFourier
namespace Band
variable (B : Band) {J k : ℕ}

def modes := (Finset.range B.m).erase 0
def excess (D t : ℝ) :=
  ∑ i ∈ B.modes, B.mass D i * exp (rate i*t)

theorem mass_zero (D : ℝ) : B.mass D 0 = D/B.L := by simp [mass,B.first,mode]

theorem split (J : ℕ) (e D t : ℝ) :
    B.thick J e D t - B.limit e D =
      ∑ i ∈ B.modes, B.mass D i * Reflection.atom J (rate i) t := by
  rw [B.thick_eq,←sum_erase_add _ _ (Finset.mem_range.mpr B.pos),
    rate_zero,Reflection.stationary,mul_one,B.mass_zero,limit,modes]
  ring

theorem squeeze (p : 0≤D) (J : ℕ) (e t : ℝ) :
    0 ≤ B.thick J e D t - B.limit e D ∧
    B.thick J e D t - B.limit e D ≤ cost J 0 * B.excess D (-|t|) := by
  rw [B.split,excess,mul_sum]
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (B.mass_nonneg p _)
      (Reflection.strict J (rate_nonneg i) _).le
  apply sum_le_sum
  intro i _
  rw [mul_left_comm (cost _ _),mul_neg]
  exact mul_le_mul_of_nonneg_left (Reflection.atom_bounds J (rate_nonneg _) _).2
    (B.mass_nonneg p _)

theorem mode_gt (u : i ∈ B.modes) : 3≤mode i := by
  have v : 1 ≤ i := Nat.pos_of_ne_zero (Finset.mem_erase.mp u).1
  exact (show (3:ℝ) = mode 1 by norm_num [mode]).trans_le (mode_mono v)

theorem scale_gain (p : 0≤D) (u : i ∈ B.modes) :
    B.mass D i * (1/rate i) ≤ D/B.L := by
  have r : mode i ≤ rate i := by unfold rate; nlinarith [B.mode_gt u]
  rw [mass,←mul_div_assoc,mul_one,div_le_iff₀ ((mode_pos _).trans_le r)]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right (mode_pos i).le (B.le i)).trans r) (div_nonneg p B.L_pos.le)

theorem excess_mass (p : 0≤D) : IntegrableOn (B.excess D) (Iic 0) ∧
    (∫ t in Iic 0, B.excess D t) ≤ 4*D/B.m := by
  have m : 0<(B.m:ℝ) := by exact_mod_cast B.pos
  have z := div_nonneg p B.L_pos.le
  have w (i) (a : i∈B.modes) : 0 < rate i :=
    lt_of_lt_of_le (by norm_num) (rate_gap (Nat.pos_of_ne_zero (Finset.mem_erase.mp a).1))
  have v (i) (a : i∈B.modes) :
      IntegrableOn (fun t => B.mass D i * exp (rate i*t)) (Iic (0:ℝ)) :=
    (integrableOn_exp_mul_Iic (w i a) 0).const_mul _
  unfold excess
  refine ⟨integrable_finsetSum _ v,?_⟩
  rw [integral_finsetSum _ v]
  calc
    _ ≤ ∑ _i ∈ B.modes, D/B.L := by
      apply sum_le_sum
      intro i hi
      rw [integral_const_mul,integral_exp_mul_Iic (w i hi),mul_zero,exp_zero]
      exact B.scale_gain p hi
    _ ≤ B.m * (D/B.L) := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ z
      exact_mod_cast (card_erase_le.trans_eq (card_range B.m))
    _ ≤ _ := by
      rw [←mul_div_assoc,div_le_div_iff₀ B.L_pos m]
      linarith only [mul_le_mul_of_nonneg_left B.L_lower p]

end Band

end

/-! ## Simultaneous limits and the absolute integral of the logarithmic deviation -/

section
open Finset
variable {i j m : ℕ} {q t r D e : ℝ}
open TimeFourier
namespace Band
variable (B : Band) {J k : ℕ}

def logTail (J : ℕ) (e D t : ℝ) :=
  log (B.thick J e D t) - log (B.limit e D)

theorem logTail_estimate (p : 0≤D) (u : 0<e) (J : ℕ) (t : ℝ) :
    |B.logTail J e D t| ≤ cost J 0 / e * B.excess D (-|t|) := by
  obtain ⟨h,w⟩ := B.squeeze p J e t
  have v := (B.limit_small p e).1
  have c := u.trans_le v
  have g := B.thick_pos p u J t
  rw [logTail,abs_of_nonneg (sub_nonneg.mpr (log_le_log c (sub_nonneg.mp h))),
    ←log_div g.ne' c.ne',div_mul_eq_mul_div]
  apply (Real.log_le_sub_one_of_pos (div_pos g c)).trans
  rw [div_sub_one c.ne']
  exact (div_le_div_of_nonneg_left h u v).trans (div_le_div_of_nonneg_right w u.le)

theorem logTail_integral (p : 0≤D) (u : 0<e) (J : ℕ) :
    Integrable (B.logTail J e D) ∧
    (∫ t, |B.logTail J e D t|) ≤ 8 * cost J 0 * D / (B.m * e) := by
  have c : Continuous (B.logTail J e D) :=
    ((B.thick_smooth J e D).continuous.log
      (fun t => (B.thick_pos p u J t).ne')).sub continuous_const
  obtain ⟨w,r⟩ := B.excess_mass p
  obtain ⟨i,v⟩ := mirrored_integral w
  have d := i.const_mul (cost J 0 / e)
  have j : Integrable (B.logTail J e D) := d.mono' c.aestronglyMeasurable
    (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact B.logTail_estimate p u J t)
  refine ⟨j,(integral_mono j.abs d (B.logTail_estimate p u J)).trans ?_⟩
  rw [integral_const_mul,v]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r (by norm_num : (0:ℝ)≤2))
    (div_nonneg (zero_le_one.trans (cost_ge J 0)) u.le)).trans_eq
  ring

theorem limit_both (p : 0≤D) (J : ℕ) (e : ℝ) :
    Tendsto (B.thick J e D) atBot (𝓝 (B.limit e D)) ∧
    Tendsto (B.thick J e D) atTop (𝓝 (B.limit e D)) := by
  refine ⟨(B.d_limit p e).congr' ((eventually_le_atBot 0).mono fun _ h =>
    (B.thick_past J e D h).symm),?_⟩
  have s (t : ℝ) (a : t≤0) : B.excess D t = B.d e D t - B.limit e D := by
    rw [←B.thick_past J e D a,B.split]
    simp only [excess,Reflection.past_atom _ _ a]
  have l : Tendsto (fun t => cost J 0 * B.excess D (-|t|)) atTop (𝓝 0) := by
    have j := ((B.d_limit p e).comp tendsto_neg_atTop_atBot).sub_const (B.limit e D)
    have h := j.const_mul (cost J 0)
    rw [sub_self,mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t a
    rw [abs_of_nonneg a,s _ (neg_nonpos.mpr a)]
    rfl
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun t => by
      rw [Real.dist_eq,abs_of_nonneg (B.squeeze p J e t).1]
      exact (B.squeeze p J e t).2) l)

end Band

end

end SlowHeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.SlowHeat.Band.excess_mass
#print axioms MigrationGeometry.Carrier.SlowHeat.Band.squeeze
#print axioms MigrationGeometry.Carrier.SlowHeat.Band.logTail_integral
#print axioms MigrationGeometry.Carrier.SlowHeat.Band.limit_both
