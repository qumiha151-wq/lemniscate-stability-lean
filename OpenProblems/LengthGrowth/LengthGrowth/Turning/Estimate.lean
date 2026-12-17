import LengthGrowth.Turning.Calibration

/-! # One-sided, convex and quantitative turning estimates -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace LengthGrowth.Turning

open Clip
def positiveForce (T : ℝ) (w k f : ℝ → ℝ) (a : ℝ) :=
  mass T w (fun u => max (f u-a*k u) 0)
def excess (T : ℝ) (w k : ℝ → ℝ) (m : ℝ) :=
  mass T w (fun u => distance m (k u))
def level (m a : ℝ) := m*(m^2/2-a)

namespace Slice

variable {T m a b : ℝ} {w k v f : ℝ → ℝ} (c : Slice T w k v f)
include c

/-- A one-sided estimate with a quantitative defect, valid at any
positive supporting value, for every real penalty. -/
theorem support (hm : 0 < m) (ha : 2*a ≤ m^2) :
    gain m a * mass T w k - m^3*length T w + m^3*excess T w k m
      ≤ positiveForce T w k f a := by
  have h := c.budget_nonneg hm ha
  have ck := c.continuous_curvature
  have cf := c.continuous_force
  have cw := c.continuous_speed
  have cd := continuous_distance hm.ne' ck
  have cp : Continuous (fun u => max (f u-a*k u) 0) := by fun_prop
  have cg : Continuous (fun u => gain m a * k u) := continuous_const.mul ck
  have ce : Continuous (fun u => m^3 * distance m (k u)) := continuous_const.mul cd
  unfold budget penalty at h
  erw [mass_sub T cw ((cp.sub cg).add (continuous_const (y := m^3))) ce,
    mass_add T cw (cp.sub cg) continuous_const, mass_sub T cw cp cg,
    mass_smul T w (gain m a) k, mass_smul T w (m^3) (fun u => distance m (k u)),
    mass_const] at h
  unfold positiveForce excess
  linarith only [h]

theorem positive_mean (hm : 0 < m) (ha : 2*a ≤ m^2)
    (mean : mass T w k = m*length T w) :
    length T w * level m a + m^3*excess T w k m ≤ positiveForce T w k f a := by
  have h := c.support hm ha
  rw [mean] at h
  unfold gain at h
  unfold level
  linarith only [h]

theorem excess_nonneg (hm : m ≠ 0) : 0 ≤ excess T w k m :=
  c.nonneg (fun _ _ => by unfold distance; positivity)

theorem excess_zero (hm : m ≠ 0) :
    excess T w k m = 0 ↔ ∀ u ∈ Icc 0 T, k u = m := by
  constructor
  · intro hz u hu
    have h := c.vanish (continuous_distance hm c.continuous_curvature)
      (fun _ _ => by unfold distance; positivity) hz u hu
    unfold distance at h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((div_eq_zero_iff.mp h).resolve_right (by positivity)))
  · intro hc
    have eq : excess T w k m = ∫ _u in (0:ℝ)..T, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le c.period_pos.le]
      exact fun u hu => by simp [distance, hc u hu]
    simp [eq]

end Slice

end LengthGrowth.Turning

namespace LengthGrowth.Turning

open Clip

def orientedForce (T : ℝ) (w k f : ℝ → ℝ) (a s : ℝ) :=
  mass T w (fun u => max (s * (f u-a*k u)) 0)

def absoluteForce (T : ℝ) (w k f : ℝ → ℝ) (a : ℝ) :=
  mass T w (fun u => |f u-a*k u|)

namespace Slice

variable {T m a b : ℝ} {w k v f : ℝ → ℝ} (c : Slice T w k v f)
include c

theorem orient {s : ℝ} (hs : |s| = 1) :
    Slice T w (fun u => s*k u) (fun u => s*v u) (fun u => s*f u) := by
  have hsq : s^2 = 1 := by rw [←sq_abs,hs,one_pow]
  refine ⟨c.period_pos,c.speed_pos,c.continuous_speed,continuous_const.mul c.continuous_force,
    fun u => ?_,fun u => ?_,by rw [c.curvature_end],by rw [c.gradient_end]⟩
  · exact ((c.curvature_deriv u).const_mul s).congr_deriv (by ring)
  · apply ((c.gradient_deriv u).const_mul s).congr_deriv
    rw [mul_pow, pow_succ s 2, hsq]
    ring

/-- Takes either sign of the mean. Only the force in that orientation
is needed to control the entire signed curvature. -/
theorem oriented (hm : m ≠ 0) (ha : 2*a ≤ m^2)
    (mean : mass T w k = m*length T w) {s : ℝ} (hs : |s| = 1) (hsign : s*m = |m|) :
    length T w * level |m| a + |m|^3*excess T w k m ≤ orientedForce T w k f a s := by
  have hav : 2*a ≤ |m|^2 := by simpa using ha
  have hmean : mass T w (fun u => s*k u) = |m| * length T w := by
    rw [mass_smul,mean,←mul_assoc,hsign]
  have h := (c.orient hs).positive_mean (abs_pos.mpr hm) hav hmean
  have he : excess T w (fun u => s*k u) |m| = excess T w k m := by
    unfold excess
    congr 1
    funext u
    have hsq : s^2 = 1 := by rw [←sq_abs,hs,one_pow]
    unfold distance
    rw [←hsign, ← mul_sub, mul_pow, mul_pow, mul_pow, hsq, one_mul, one_mul, one_mul]
  rw [he] at h
  simpa only [orientedForce,positiveForce,mul_sub,mul_left_comm a s] using h

theorem absolute (hm : m ≠ 0) (ha : 2*a ≤ m^2)
    (mean : mass T w k = m*length T w) :
    length T w * level |m| a + |m|^3*excess T w k m ≤ absoluteForce T w k f a := by
  obtain ⟨s,hs,hsign⟩ : ∃ s : ℝ, |s| = 1 ∧ s*m = |m| := by
    rcases le_total 0 m with h|h
    · exact ⟨1,abs_one,by rw [one_mul,abs_of_nonneg h]⟩
    · exact ⟨-1,by norm_num,by rw [neg_one_mul,abs_of_nonpos h]⟩
  apply (c.oriented hm ha mean hs hsign).trans
  have cf := c.continuous_force
  have ck := c.continuous_curvature
  have cw := c.continuous_speed
  unfold orientedForce absoluteForce mass
  apply intervalIntegral.integral_mono_on c.period_pos.le
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro u _
  apply mul_le_mul_of_nonneg_right _ (c.speed_pos u).le
  refine max_le ?_ (abs_nonneg _)
  exact (le_abs_self _).trans (by rw [abs_mul,hs,one_mul])

end Slice

end LengthGrowth.Turning

namespace LengthGrowth.Turning

def effective (T : ℝ) (w k : ℝ → ℝ) (m a : ℝ) :=
  level |m| a + |m|^3*excess T w k m / length T w

namespace Slice

variable {T m a b : ℝ} {w k v f : ℝ → ℝ} (c : Slice T w k v f)
include c

theorem effective_ge (hm : m ≠ 0) (a : ℝ) :
    level |m| a ≤ effective T w k m a :=
  le_add_of_nonneg_right (div_nonneg
    (mul_nonneg (by positivity) (c.excess_nonneg hm)) c.length_pos.le)

theorem effective_eq (hm : m ≠ 0) (a : ℝ) :
    effective T w k m a = level |m| a ↔ ∀ u ∈ Icc 0 T, k u = m := by
  unfold effective
  rw [add_eq_left,div_eq_zero_iff,mul_eq_zero,←c.excess_zero hm]
  have hn : |m|^3 ≠ 0 := by positivity
  simp [hn,c.length_pos.ne']

theorem effective_bound (hm : m ≠ 0) (ha : 2*a ≤ m^2)
    (mean : mass T w k = m*length T w) :
    length T w * effective T w k m a ≤ absoluteForce T w k f a := by
  unfold effective
  rw [mul_add,mul_div_cancel₀ _ c.length_pos.ne']
  exact c.absolute hm ha mean

/-- Any nondecreasing convex loss, presented by a supporting line at
the improved lower bound for the mean absolute force. -/
theorem convex (hm : m ≠ 0) (ha : 2*a ≤ m^2)
    (mean : mass T w k = m*length T w)
    (Φ : ℝ → ℝ) (cp : Continuous Φ) {d : ℝ} (hd : 0 ≤ d)
    (supporting : ∀ y : ℝ, 0 ≤ y →
      Φ (effective T w k m a) + d*(y-effective T w k m a) ≤ Φ y) :
    length T w * Φ (effective T w k m a) ≤
      mass T w (fun u => Φ |f u-a*k u|) := by
  let z := effective T w k m a
  let x := fun u => |f u-a*k u|
  have cx : Continuous x :=
    (c.continuous_force.sub (continuous_const.mul c.continuous_curvature)).abs
  have cw := c.continuous_speed
  let g := fun u => Φ z + d*(x u-z)
  have cg : Continuous g := by unfold g; fun_prop
  have hl : mass T w g ≤ mass T w (fun u => Φ (x u)) :=
    intervalIntegral.integral_mono_on c.period_pos.le ((cg.mul cw).intervalIntegrable _ _)
      (((cp.comp cx).mul cw).intervalIntegrable _ _)
      (fun u _ => mul_le_mul_of_nonneg_right (supporting _ (abs_nonneg _)) (c.speed_pos u).le)
  apply le_trans _ hl
  unfold g
  erw [mass_add T cw continuous_const (continuous_const.mul (cx.sub continuous_const)),
    mass_const,mass_smul T w d (fun u => x u-z),mass_sub T cw cx continuous_const,mass_const]
  rw [mul_comm (length T w)]
  apply le_add_of_nonneg_right
  apply mul_nonneg hd
  rw [mul_comm z]
  exact sub_nonneg.mpr (c.effective_bound hm ha mean)

theorem quantitative_square (hm : m ≠ 0) (ha : 2*a ≤ m^2)
    (mean : mass T w k = m*length T w) :
    length T w * effective T w k m a ^ 2 ≤ dissipation T w k f a := by
  let z := effective T w k m a
  have hp : 0 ≤ z := le_trans (by
    unfold level
    rw [sq_abs]
    exact mul_nonneg (abs_nonneg _) (by linarith)) (c.effective_ge hm a)
  have he := c.convex hm ha mean (fun x => x^2) (continuous_id.pow 2)
    (d := 2*z) (by positivity) (fun y _ => by
      change z^2 + 2*z*(y-z) ≤ y^2
      linarith only [sq_nonneg (y-z)])
  simpa only [sq_abs,dissipation] using he

end Slice

end LengthGrowth.Turning

namespace LengthGrowth.Turning

/-- Dimensionless defect factor. It lies in [1,3] when m is nonzero. -/
def factor (T : ℝ) (w k : ℝ → ℝ) (m : ℝ) :=
  1 + 2*excess T w k m / length T w

namespace Slice

variable {T m a b : ℝ} {w k v f : ℝ → ℝ} (c : Slice T w k v f)
include c

theorem factor_bounds (hm : m ≠ 0) :
    1 ≤ factor T w k m ∧ factor T w k m ≤ 3 := by
  have lo := c.excess_nonneg hm
  have ck := c.continuous_curvature
  have cw := c.continuous_speed
  have le : excess T w k m ≤ length T w := by
    refine intervalIntegral.integral_mono_on c.period_pos.le
      (((Clip.continuous_distance hm ck).mul cw).intervalIntegrable _ _)
      (cw.intervalIntegrable _ _) ?_
    exact fun u _ => mul_le_of_le_one_left (c.speed_pos u).le (by
      unfold Clip.distance
      rw [div_le_iff₀ (by positivity)]
      linarith only [sq_nonneg (k u+m)])
  unfold factor
  have hp := c.length_pos
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · have ht : 2*excess T w k m/length T w ≤ 2 :=
      (div_le_iff₀ hp).mpr (by linarith)
    linarith

theorem factor_eq (hm : m ≠ 0) :
    factor T w k m = 1 ↔ ∀ u ∈ Icc 0 T, k u = m := by
  unfold factor
  rw [add_eq_left,div_eq_zero_iff,←c.excess_zero hm]
  simp [c.length_pos.ne']

theorem free_absolute (hm : m ≠ 0) (mean : mass T w k = m*length T w) :
    |mass T w k|^3 * factor T w k m / (2*length T w^2) ≤
      mass T w (fun u => |f u|) := by
  have h := c.effective_bound hm (a := 0) (by simp [sq_nonneg]) mean
  simp only [absoluteForce,zero_mul,sub_zero] at h
  apply le_trans _ h
  apply le_of_eq
  have hp := c.length_pos
  rw [mean,abs_mul,abs_of_pos hp]
  unfold factor effective level
  field_simp
  ring

theorem free_square (hm : m ≠ 0) (mean : mass T w k = m*length T w) :
    (mass T w k)^6 * (factor T w k m)^2 / (4*length T w^5) ≤
      mass T w (fun u => (f u)^2) := by
  have h := c.quantitative_square hm (a := 0) (by simp [sq_nonneg]) mean
  simp only [dissipation,zero_mul,sub_zero] at h
  apply le_trans _ h
  apply le_of_eq
  have hp := c.length_pos
  rw [mean]
  unfold factor effective level
  have he : |m|^6 = m^6 := by
    rw [show 6 = 2*3 from rfl, pow_mul, pow_mul, sq_abs]
  field_simp
  ring_nf
  rw [he]
  ring

end Slice

end LengthGrowth.Turning

#print axioms LengthGrowth.Turning.Slice.support
#print axioms LengthGrowth.Turning.Slice.positive_mean
#print axioms LengthGrowth.Turning.Slice.excess_zero
#print axioms LengthGrowth.Turning.Slice.oriented
#print axioms LengthGrowth.Turning.Slice.absolute
#print axioms LengthGrowth.Turning.Slice.convex
#print axioms LengthGrowth.Turning.Slice.quantitative_square
#print axioms LengthGrowth.Turning.Slice.free_absolute
#print axioms LengthGrowth.Turning.Slice.free_square
