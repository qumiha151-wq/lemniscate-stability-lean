import Migration.Drift.Average

/-! Differentiation, decay and exact balance on the positive quadrant. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Drift
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open MeasureTheory Real
open scoped Interval

/-- The positive half-line integral. -/
def mass (f : ℝ → ℝ) : ℝ := ∫ x in Ioi (0 : ℝ), f x

theorem mass_smul (c : ℝ) (f : ℝ → ℝ) :
    mass (fun x => c * f x) = c * mass f := by
  unfold mass
  rw [integral_const_mul]

theorem exp_le_one {t : ℝ} (ht : 0 ≤ t) : exp (-t) ≤ 1 := by
  simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (neg_nonpos.mpr ht)

theorem exp_int (C : ℝ) :
    IntegrableOn (fun t => C * exp (-t)) (Ioi (0:ℝ)) :=
  (integrableOn_exp_neg_Ioi 0).const_mul _

/-- One-sided exponential decay with an arbitrary constant. -/
structure Decay (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  bd : ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t → |f t| ≤ C * exp (-t)

variable {f : ℝ → ℝ}

theorem Decay.integrable (h : Decay f) : IntegrableOn f (Ioi (0:ℝ)) := by
  obtain ⟨C,_,hC⟩ := h.bd
  exact (exp_int C).mono' h.cont.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by
      rw [Real.norm_eq_abs]
      exact hC x (le_of_lt hx))

theorem Decay.tends (h : Decay f) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := h.bd
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  rw [mul_zero] at ht
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    ((eventually_ge_atTop (0:ℝ)).mono fun t h => hC t h) ht

theorem mass_bound {C : ℝ} (hb : ∀ t, 0 ≤ t → |f t| ≤ C * exp (-t)) :
    |mass f| ≤ C := by
  have hh := norm_integral_le_of_norm_le (f := f) (exp_int C)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by
      rw [Real.norm_eq_abs]; exact hb x (le_of_lt hx))
  rw [Real.norm_eq_abs, integral_const_mul, integral_exp_neg_Ioi, neg_zero, Real.exp_zero,
    mul_one] at hh
  exact hh

/-- Product decay on the positive quadrant. Only separate continuity is needed. -/
structure Kernel (F : ℝ → ℝ → ℝ) : Prop where
  vert : ∀ t, Continuous (F t)
  horiz : ∀ s, Continuous (fun t => F t s)
  bd : ∃ C, 0 ≤ C ∧ ∀ t s, 0 ≤ t → 0 ≤ s → |F t s| ≤ C * exp (-t) * exp (-s)

variable {F G : ℝ → ℝ → ℝ}

namespace Kernel

theorem section_decay (h : Kernel F) {t : ℝ} (ht : 0 ≤ t) : Decay (F t) := by
  obtain ⟨C,hC,bd⟩ := h.bd
  exact ⟨h.vert t, C * exp (-t), by positivity, fun s hs => bd t s ht hs⟩

theorem zero (h : Kernel F) : Decay (fun t => F t 0) := by
  obtain ⟨C,hC,bd⟩ := h.bd
  exact ⟨h.horiz 0,C,hC,fun t ht => by simpa using bd t 0 ht le_rfl⟩

theorem uniform_bound (h : Kernel F) :
    ∃ C, ∀ s, 0 < s → ∀ t, 0 ≤ t → ‖F t s‖ ≤ C * exp (-s) := by
  obtain ⟨C,hC,bd⟩ := h.bd
  refine ⟨C,fun s hs t ht => ?_⟩
  rw [Real.norm_eq_abs]
  exact (bd t s ht hs.le).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hC (exp_le_one ht)) (Real.exp_pos _).le)

theorem mass_cont (h : Kernel F) :
    ContinuousWithinAt (fun t => mass (F t)) (Ici 0) 0 := by
  obtain ⟨C,hC⟩ := h.uniform_bound
  exact tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi (0:ℝ))) (F := F) (f := F 0) (fun s => C * exp (-s))
    (Eventually.of_forall fun t => (h.vert t).aestronglyMeasurable)
    (Eventually.mono (show ∀ᶠ t in 𝓝[≥] (0:ℝ), 0 ≤ t from self_mem_nhdsWithin) fun t ht =>
      ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => hC s hs t ht)
    (exp_int C) (ae_of_all _ fun s => (h.horiz s).continuousWithinAt)

theorem mass_tends (h : Kernel F) : Tendsto (fun t => mass (F t)) atTop (𝓝 0) := by
  obtain ⟨C,_,bd⟩ := h.bd
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  rw [mul_zero] at ht
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    ((eventually_ge_atTop (0:ℝ)).mono fun t h =>
      mass_bound (fun s hs => bd t s h hs)) ht

theorem mass_deriv (h : Kernel F) (g : Kernel G)
    (hd : ∀ s, 0 < s → ∀ t, 0 < t → HasDerivAt (fun y => F y s) (G t s) t)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y => mass (F y)) (mass (G t)) t := by
  obtain ⟨C,hC⟩ := g.uniform_bound
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0:ℝ))) (F := F) (F' := G) (bound := fun s => C * exp (-s))
    (Ioi_mem_nhds ht)
    (Eventually.of_forall fun a => (h.vert a).aestronglyMeasurable)
    (h.section_decay ht.le).integrable (g.vert t).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs a ha => hC s hs a (le_of_lt ha))
    (exp_int C)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs a ha => hd s hs a ha)).2

theorem smul (h : Kernel F) (c : ℝ) : Kernel (fun t s => c * F t s) := by
  obtain ⟨C,hC,bd⟩ := h.bd
  refine ⟨fun t => continuous_const.mul (h.vert t),fun s => continuous_const.mul (h.horiz s),
    |c| * C,by positivity,fun t s ht hs => ?_⟩
  rw [abs_mul,mul_assoc |c|, mul_assoc |c|]
  exact mul_le_mul_of_nonneg_left (bd t s ht hs) (abs_nonneg c)

end Kernel

end

section

open MeasureTheory Real
open scoped Interval

/-- The equations for the cubic heat moment and the mixed density moment. -/
structure Transport (J R S : ℝ → ℝ → ℝ) (A : ℝ → ℝ) : Prop where
  hJ : Kernel J
  hR : Kernel R
  hS : Kernel S
  hA : Decay A
  time : ∀ s, 0 < s → ∀ t, 0 < t → HasDerivAt (fun y => J y s) (R t s) t
  fourth : ∀ t, 0 ≤ t → ∀ s, 0 < s → HasDerivAt (J t) (S t s) s
  mixed : ∀ s, 0 < s → ∀ t, 0 < t → HasDerivAt (fun y => R y s) (-2 * S t s) t
  density : ∀ t, 0 < t → HasDerivAt A (J t 0) t

variable {J R S : ℝ → ℝ → ℝ} {A : ℝ → ℝ}

namespace Transport

theorem flux_mass (p : Transport J R S A) {t : ℝ} (ht : 0 ≤ t) :
    mass (S t) = - J t 0 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    (p.hJ.vert t).continuousWithinAt (p.fourth t ht)
    (p.hS.section_decay ht).integrable (p.hJ.section_decay ht).tends
  exact h.trans (zero_sub _)

theorem acceleration (p : Transport J R S A) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y => mass (R y)) (2 * J t 0) t := by
  have h := p.hR.mass_deriv (p.hS.smul (-2)) p.mixed ht
  rw [mass_smul, p.flux_mass ht.le, neg_mul_neg] at h
  exact h

/-- The derivative identity at every strictly positive heat age. -/
theorem balance (p : Transport J R S A) {t : ℝ} (ht : 0 < t) :
    mass (R t) = 2 * A t := by
  have ha : IntegrableOn (fun x => 2 * J x 0) (Ioi t) :=
    IntegrableOn.mono_set (p.hJ.zero.integrable.const_mul (2:ℝ)) (Ioi_subset_Ioi ht.le)
  have h1 := integral_Ioi_of_hasDerivAt_of_tendsto
    (p.acceleration ht).continuousAt.continuousWithinAt
    (fun x (hx : x ∈ Ioi t) => p.acceleration (lt_trans ht hx)) ha p.hR.mass_tends
  have lim := p.hA.tends.const_mul (2:ℝ)
  rw [mul_zero] at lim
  have h2 := integral_Ioi_of_hasDerivAt_of_tendsto
    ((continuous_const (y := (2:ℝ))).mul p.hA.cont).continuousWithinAt (fun x (hx : x ∈ Ioi t) =>
      (p.density x (lt_trans ht hx)).const_mul 2) ha lim
  have e : (0:ℝ) - mass (R t) = 0 - 2 * A t := h1.symm.trans h2
  linarith

/-- One identity on the full quadrant. The trace at heat age zero is included. -/
theorem total (p : Transport J R S A) :
    -2 * mass A = mass (J 0) := by
  have der (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun y => mass (J y)) (2 * A t) t := by
    rw [← p.balance ht]
    exact p.hJ.mass_deriv p.hR p.time ht
  have h := integral_Ioi_of_hasDerivAt_of_tendsto p.hJ.mass_cont der
    (p.hA.integrable.const_mul 2) p.hJ.mass_tends
  change mass (fun t => 2 * A t) = 0 - mass (J 0) at h
  rw [mass_smul] at h
  linarith

end Transport

end

end MigrationGeometry.Drift
