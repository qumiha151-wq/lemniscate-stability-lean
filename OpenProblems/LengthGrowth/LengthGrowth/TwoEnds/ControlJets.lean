import LengthGrowth.TwoEnds.LocalColumns

/-! # Right-supported perturbations with a uniform four-derivative bound -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows LengthGrowth.RotatingFront.Rows.Join

open Real

variable {a : Profile} {M L R : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

open LengthGrowth.Inflections

open Corrector

variable {D C B N : ℝ} {w v : ℝ → ℝ}

def Inside (L : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ y, y < L/2 ∨ 3*L/4 < y → f =ᶠ[𝓝 y] 0

variable (p : UnitMass L B w) (q : Normalized L N v)
include p q

theorem trial_inside (C : ℝ) (z : ℝ × ℝ) : Inside L (trialChange L C w v z) := by
  intro y h
  have i : L-y < L/4 ∨ L/2 < L-y := by rcases h with j|j <;> [right;left] <;> linarith
  have t : Tendsto (fun x => L-x) (𝓝 y) (𝓝 (L-y)) := (continuous_const.sub continuous_id).continuousAt
  filter_upwards [t.eventually (p.outside _ i),t.eventually (q.outside _ i)] with x a b
  simp [trialChange,a,b]

omit p q in
theorem trial_smooth (i : ContDiff ℝ ∞ w) (j : ContDiff ℝ ∞ v)
    (C : ℝ) (z : ℝ × ℝ) : ContDiff ℝ ∞ (trialChange L C w v z) :=
  (contDiff_const.mul (i.comp (contDiff_const.sub contDiff_id))).add
    (contDiff_const.mul (j.comp (contDiff_const.sub contDiff_id)))

theorem trial_jet (C : ℝ) (z : ℝ × ℝ) (x : ℝ) {j : ℕ} (i : j ≤ 4) :
    |iteratedDeriv j (trialChange L C w v z) x| ≤
      |z.1| *(B*L⁻¹)+|z.2-C*z.1| *(N*L⁻¹) := by
  have h : (j : ℕ∞ω) ≤ 4 := by exact_mod_cast i
  have a : ContDiffAt ℝ j (fun t => w (L-t)) x :=
    (p.smooth.comp (contDiff_const.sub contDiff_id)).contDiffAt.of_le h
  have b : ContDiffAt ℝ j (fun t => v (L-t)) x :=
    (q.smooth.comp (contDiff_const.sub contDiff_id)).contDiffAt.of_le h
  unfold trialChange
  rw [iteratedDeriv_fun_add (contDiffAt_const.mul a) (contDiffAt_const.mul b),
    iteratedDeriv_const_mul _ a, iteratedDeriv_const_mul _ b,
    iteratedDeriv_comp_const_sub, iteratedDeriv_comp_const_sub]
  apply (abs_add_le _ _).trans
  simp only [smul_eq_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (p.size _ _ i) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (q.size _ _ i) (abs_nonneg _))

omit p q in
theorem smooth_controls :
    ∃ B N : ℝ, 0 ≤ B ∧ 0 ≤ N ∧ ∀ L : ℝ, 1 ≤ L →
      ∃ w v, UnitMass L B w ∧ Normalized L N v ∧ ContDiff ℝ ∞ w ∧ ContDiff ℝ ∞ v := by
  obtain ⟨ζ,m,hζ,hm,hs,hi,hb⟩ := exists_cutoff
  refine ⟨2*m,96*m,by positivity,by positivity,fun L l => ?_⟩
  let χ := window ζ L⁻¹
  have j : ContDiff ℝ ∞ χ := window_smooth hζ _
  have j' := (contDiff_infty_iff_deriv.mp j).2
  have j'' := (contDiff_infty_iff_deriv.mp j').2
  have a : ContDiff ℝ ∞ (massMode χ) := contDiff_const.mul (j.add j'')
  have b : ContDiff ℝ ∞ (Corrector.mode χ) := by
    have e : ContDiff ℝ ∞ (Corrector.potential χ) := by
      unfold Corrector.potential
      fun_prop
    exact (contDiff_infty_iff_deriv.mp e).2
  have p := zero_lt_one.trans_le l
  have t := inv_pos.mpr p
  have r := inv_le_one_of_one_le₀ l
  have d := mass_calibration hζ hs hi t
  have e := exact_calibration hζ hs hi t
  rw [inv_inv] at d e
  have s (y) (h : y < L/4 ∨ L/2 < y) : L⁻¹*y < 1/4 ∨ 1/2 < L⁻¹*y := by
    rw [inv_mul_eq_div]
    exact h.imp (fun k => (div_lt_iff₀ p).mpr (by linarith))
      (fun k => (lt_div_iff₀ p).mpr (by linarith))
  have est := mode_estimates hζ hb t r
  refine ⟨_,_,⟨smooth_nat a 4,fun y h => mass_support hs _ _ (s y h),
    d.1,d.2,?_,?_⟩,⟨smooth_nat b 4,fun y h => mode_support hs _ _ (s y h),
    e.1,e.2,fun y => (est y).1,?_⟩,a,b⟩
  · exact fun y n hn => (mass_bound hζ hb t r y 0 n (Nat.zero_le _) hn).trans_eq (by ring)
  · exact fun y n hj hn => (mass_bound hζ hb t r y 1 n hj hn).trans_eq (by ring)
  exact fun y => (est y).2.trans
    (mul_le_mul_of_nonneg_right (by linarith only [hm]) (sq_nonneg _))

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.trial_inside
#print axioms LengthGrowth.TwoEnds.trial_smooth
#print axioms LengthGrowth.TwoEnds.trial_jet
#print axioms LengthGrowth.TwoEnds.smooth_controls
