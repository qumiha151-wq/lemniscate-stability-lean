import Migration.Carrier.Flattening.PinnedDecay
import Migration.Carrier.AffineCell.TimeContinuousLabels
import Mathlib.Analysis.SpecificLimits.Normed

/-! # All spatial jets of every weighted profile pass through reciprocal time zero -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Flattening

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  AffineCell Smoothing
variable {r t P D a b x y s : ℝ} {f : ℝ → ℝ} {θ ψ u v : ℝ → ℝ → ℝ}
  {j k : ℕ} {n : ℤ} {M L : ℤ → ℝ}

variable (A : Run P)

def invert (j : ℕ) (u : ℝ → ℝ → ℝ) (s x : ℝ) :=
  if 0 < s then (s⁻¹)^j * u s⁻¹ x else 0

theorem pow_exp (C : ℝ) (d : 0 < r) (j : ℕ) :
    Tendsto (fun t : ℝ => t^j * (C * exp (-r*t))) atTop (𝓝 0) := by
  have y : Tendsto (fun t : ℝ => r*t) atTop atTop := tendsto_id.const_mul_atTop d
  have w := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp y).const_mul (C / r^j)
  rw [mul_zero] at w
  apply w.congr'
  filter_upwards with t
  simp only [Function.comp_apply,mul_pow,neg_mul]
  field_simp

theorem invert_base (C : ℝ) (d : 0 < r) (j : ℕ) :
    ContinuousAt (fun s : ℝ => if 0 < s then (s⁻¹)^j * (C*exp (-r*s⁻¹)) else 0) 0 := by
  rw [continuousAt_iff_continuous_left_right,← continuousWithinAt_Ioi_iff_Ici]
  constructor
  · exact (continuousWithinAt_const (b:=(0:ℝ))).congr
      (fun y i => if_neg (not_lt_of_ge i)) (if_neg (lt_irrefl _))
  rw [ContinuousWithinAt,if_neg (lt_irrefl (0:ℝ))]
  apply ((pow_exp C d j).comp tendsto_inv_nhdsGT_zero).congr'
  filter_upwards [self_mem_nhdsWithin] with s h using (if_pos h).symm

theorem invert_cont (c : Continuous (Function.uncurry u))
    (w : ∃ C ≥ 0, ∃ r > 0, ∀ t ≥ 0, ∀ x, ‖u t x‖ ≤ C * exp (-r*t)) (j : ℕ) :
    Continuous (Function.uncurry (invert j u)) := by
  obtain ⟨C,_,r,d,h⟩ := w
  apply continuous_iff_continuousAt.mpr
  rintro ⟨s,x⟩
  rcases lt_trichotomy s 0 with p|rfl|p
  · apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds p)] with z l
    exact if_neg (not_lt_of_ge l.le)
  · rw [ContinuousAt,Function.uncurry_apply_pair,invert,if_neg (lt_irrefl (0:ℝ)),
      tendsto_zero_iff_norm_tendsto_zero]
    have h₀ := (invert_base C d j).tendsto.comp
      (continuousAt_fst (p:=((0:ℝ),x))).tendsto
    rw [if_neg (lt_irrefl (0:ℝ))] at h₀
    apply squeeze_zero (fun z => norm_nonneg _) _ h₀
    rintro ⟨a,b⟩
    simp only [Function.comp_apply,Function.uncurry_apply_pair,invert]
    split
    · next k =>
        have b₀ := inv_pos.mpr k
        rw [norm_mul,Real.norm_eq_abs,abs_of_pos (pow_pos b₀ j)]
        exact mul_le_mul_of_nonneg_left (h _ b₀.le _) (by positivity)
    exact (norm_zero).le
  have a : ContinuousAt (fun z : ℝ × ℝ => z.1⁻¹) (s,x) := continuousAt_fst.inv₀ p.ne'
  have b := c.continuousAt.comp (x:=(s,x)) (f:=fun z : ℝ × ℝ => (z.1⁻¹,z.2))
    (a.prodMk continuousAt_snd)
  apply ((a.pow j).mul b).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds p)] with z l
  exact if_pos l

end

/-! ## All spatial derivatives extend continuously through reciprocal time zero -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.AngleRecovery
  AffineCell Smoothing
variable {r t P D a b x y s : ℝ} {f : ℝ → ℝ} {θ ψ u v : ℝ → ℝ → ℝ}
  {j k : ℕ} {n : ℤ} {M L : ℤ → ℝ}

variable (A : Run P)

theorem space_cont (h : ∀ j, SpaceOrder j u) (k : ℕ) :
    Continuous (Function.uncurry (fun t => iteratedDeriv k (u t))) := by
  induction k generalizing u with
  | zero => simpa only [iteratedDeriv_zero] using (h 0).cont
  | succ k ih =>
    simp only [iteratedDeriv_succ']
    exact ih (fun j => (h (j+1)).partial)

theorem pinned_cont (k : ℕ) :
    Continuous (Function.uncurry (fun t => iteratedDeriv k (pin (A.angle t)))) := by
  have h (j : ℕ) : SpaceOrder j A.angle := fun a b => A.angle_slab a b j
  cases k with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact ((h 0).cont.sub ((h 0).cont.comp (f:=fun z : ℝ × ℝ => (z.1,0))
      (continuous_fst.prodMk continuous_const)))
  | succ k =>
    simp only [pin_jet]
    exact space_cont h _

def profile (j : ℕ) := invert j (fun t => pin (A.angle t))

theorem pos_eq (p : 0 < s) (j : ℕ) :
    profile A j s = fun x => (s⁻¹)^j * pin (A.angle s⁻¹) x := by
  funext x
  exact if_pos p

theorem neg_eq (p : s ≤ 0) (j : ℕ) : profile A j s = fun _ => 0 := by
  funext x
  exact if_neg p.not_gt

theorem pin_smooth (t : ℝ) : ContDiff ℝ ∞ (pin (A.angle t)) :=
  (A.regular t).sub contDiff_const

theorem profile_smooth (j : ℕ) (s : ℝ) : ContDiff ℝ ∞ (profile A j s) := by
  rcases lt_or_ge 0 s with i|i
  · rw [pos_eq A i]
    exact contDiff_const.mul (pin_smooth A _)
  rw [neg_eq A i]
  exact contDiff_const

theorem profile_jet (j k : ℕ) :
    (fun t => iteratedDeriv k (profile A j t)) =
      invert j (fun t => iteratedDeriv k (pin (A.angle t))) := by
  funext t x
  rw [invert]
  split
  · next i =>
    rw [pos_eq A i]
    exact iteratedDeriv_const_mul _ ((pin_smooth A _).of_le (by exact_mod_cast le_top)).contDiffAt
  next i =>
    rw [neg_eq A (le_of_not_gt i),iteratedDeriv_const]
    simp

theorem profile_space (j k : ℕ) : SpaceOrder k (profile A j) := by
  intro a b
  refine ⟨fun t _ => (profile_smooth A j t).of_le (by exact_mod_cast le_top),fun n _ => ?_⟩
  apply limit_strip
  rw [profile_jet]
  exact invert_cont (pinned_cont A _) (pinned_decay A _) j

end

end Flattening

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Flattening.pow_exp
#print axioms MigrationGeometry.Carrier.Flattening.invert_cont
#print axioms MigrationGeometry.Carrier.Flattening.profile_jet
#print axioms MigrationGeometry.Carrier.Flattening.profile_space
