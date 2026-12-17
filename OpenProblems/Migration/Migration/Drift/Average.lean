import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Spatial averages and cancellation by endpoint traces. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Drift
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open MeasureTheory Real
open scoped Interval

/-- Normalized integral over one period. -/
def avg (L : ℝ) (f : ℝ → ℝ) : ℝ := L⁻¹ * ∫ x in (0 : ℝ)..L, f x

variable {L : ℝ}

theorem avg_const (hL : 0 < L) (c : ℝ) : avg L (fun _ => c) = c := by
  simp only [avg, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

theorem avg_smul (L c : ℝ) (f : ℝ → ℝ) :
    avg L (fun x => c * f x) = c * avg L f := by
  rw [avg, avg, intervalIntegral.integral_const_mul]; ring

theorem avg_bound {f : ℝ → ℝ} {C : ℝ} (hL : 0 < L) (h : ∀ x, |f x| ≤ C) :
    |avg L f| ≤ C := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := L) (f := f) (C := C) (fun x _ => by simpa using h x)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hL] at hh
  rw [avg, abs_mul, abs_inv, abs_of_pos hL, inv_mul_le_iff₀ hL, mul_comm L]
  exact hh

/-- A flux with equal endpoint traces does not change the average. -/
theorem avg_flux {f g flux : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, HasDerivAt flux (f x - g x) x) (hp : flux L = flux 0) :
    avg L f = avg L g := by
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := L) (f' := fun x => f x - g x) (fun x _ => h x)
      ((hf.sub hg).intervalIntegrable _ _)
  rw [hp, sub_self, intervalIntegral.integral_sub
    (hf.intervalIntegrable ..) (hg.intervalIntegrable ..)] at e
  rw [avg, avg, sub_eq_zero.mp e]

theorem continuous_avg {α : Type*} [TopologicalSpace α] {f : α → ℝ → ℝ}
    (hf : Continuous (fun p : α × ℝ => f p.1 p.2)) (L : ℝ) :
    Continuous (fun a => avg L (f a)) :=
  continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := f) hf 0 L)

/-- Differentiation of a spatial average. Only an interior time derivative is required. -/
theorem avg_deriv {f df : ℝ → ℝ → ℝ} {t : ℝ} (hL : 0 < L) (ht : 0 < t)
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hd : Continuous (fun p : ℝ × ℝ => df p.1 p.2))
    (he : ∀ a, 0 < a → ∀ x, HasDerivAt (fun v => f v x) (df a x) a) :
    HasDerivAt (fun a => avg L (f a)) (avg L (df t)) t := by
  have cf (a : ℝ) : Continuous (f a) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have cd (a : ℝ) : Continuous (df a) :=
    hd.comp (continuous_const.prodMk continuous_id)
  let R := Icc (t/2) (t+1)
  have hn : R ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (R ×ˢ Icc (0:ℝ) L)).exists_bound_of_continuousOn hd.continuousOn
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc (0:ℝ) L)) (F := f) (F' := df) (bound := fun _ => C) hn
    (Eventually.of_forall fun a => (cf a).aestronglyMeasurable) (cf t).integrableOn_Ioc
    (cd t).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx a ha =>
      hC (a,x) ⟨ha,hx.1.le,hx.2⟩) (continuous_const (y := C)).integrableOn_Ioc
    (ae_of_all _ fun x a ha => he a (lt_of_lt_of_le (half_pos ht) ha.1) x)).2
  simp only [avg, intervalIntegral.integral_of_le hL.le]
  exact h.const_mul _

end

section

/-- Equal traces through order three suffice. No frequency cutoffs. -/
structure Spatial (L : ℝ) (u ux uxx uxxx u4 : ℝ → ℝ) : Prop where
  d0 : ∀ x, HasDerivAt u (ux x) x
  d1 : ∀ x, HasDerivAt ux (uxx x) x
  d2 : ∀ x, HasDerivAt uxx (uxxx x) x
  d3 : ∀ x, HasDerivAt uxxx (u4 x) x
  c4 : Continuous u4
  p0 : u L = u 0
  p1 : ux L = ux 0
  p2 : uxx L = uxx 0
  p3 : uxxx L = uxxx 0

/-- Spatial jets of the slope and the density correction. -/
structure DensitySlice (L : ℝ) (u z v vx vxx : ℝ → ℝ) : Prop where
  dz : ∀ x, HasDerivAt z (u x) x
  dv : ∀ x, HasDerivAt v (vx x) x
  dvx : ∀ x, HasDerivAt vx (vxx x) x
  cvxx : Continuous vxx
  pz : z L = z 0
  pv : v L = v 0
  pvx : vx L = vx 0

variable {L : ℝ} {u ux uxx uxxx u4 z v vx vxx : ℝ → ℝ}

theorem Spatial.cont (h : Spatial L u ux uxx uxxx u4) : Continuous u :=
  continuous_iff_continuousAt.mpr fun x => (h.d0 x).continuousAt

theorem Spatial.cont₁ (h : Spatial L u ux uxx uxxx u4) : Continuous ux :=
  continuous_iff_continuousAt.mpr fun x => (h.d1 x).continuousAt

theorem Spatial.cont₂ (h : Spatial L u ux uxx uxxx u4) : Continuous uxx :=
  continuous_iff_continuousAt.mpr fun x => (h.d2 x).continuousAt

theorem DensitySlice.cont (d : DensitySlice L u z v vx vxx) : Continuous v :=
  continuous_iff_continuousAt.mpr fun x => (d.dv x).continuousAt

theorem DensitySlice.slope_cont (d : DensitySlice L u z v vx vxx) : Continuous z :=
  continuous_iff_continuousAt.mpr fun x => (d.dz x).continuousAt

theorem drop_slope_square (h : Spatial L u ux uxx uxxx u4)
    (d : DensitySlice L u z v vx vxx) :
    avg L (fun x => (v x - z x ^ 2) * u x) = avg L (fun x => v x * u x) := by
  refine avg_flux (flux := fun x => -(1/3:ℝ) * z x ^ 3)
    ((d.cont.sub (d.slope_cont.pow 2)).mul h.cont) (d.cont.mul h.cont) ?_ ?_
  · intro x
    convert ((d.dz x).pow 3).const_mul (-(1/3:ℝ)) using 1
    all_goals first | rfl | (norm_num [Pi.pow_apply]; ring)
  · rw [d.pz]

theorem density_flux (h : Spatial L u ux uxx uxxx u4)
    (d : DensitySlice L u z v vx vxx) :
    avg L (fun x => (-vxx x + 2 * u x ^ 2 + 2 * z x * ux x) * u x + v x * uxx x) =
      avg L (fun x => u x ^ 3) := by
  have cu := h.cont
  have cv := d.cont
  have cz := d.slope_cont
  have cxx := d.cvxx
  have cx := h.cont₁
  have ch := h.cont₂
  refine avg_flux (flux := fun x => v x * ux x - vx x * u x + z x * u x ^ 2)
    (by fun_prop) (cu.pow 3) ?_ ?_
  · intro x
    convert (((d.dv x).mul (h.d1 x)).sub ((d.dvx x).mul (h.d0 x))).add
      ((d.dz x).mul ((h.d0 x).pow 2)) using 1
    all_goals first | rfl | (norm_num [Pi.pow_apply]; ring)
  · rw [d.pv, h.p1, d.pvx, h.p0, d.pz]

theorem cubic_flux (h : Spatial L u ux uxx uxxx u4) :
    avg L (fun x => 6 * u x * uxx x ^ 2 + 3 * u x ^ 2 * u4 x) =
      -2 * avg L (fun x => -3 * u x ^ 2 * u4 x) := by
  have cu := h.cont
  have ch := h.cont₂
  have cj := h.c4
  rw [← avg_smul]
  refine avg_flux
    (flux := fun x => -3 * u x ^ 2 * uxxx x + 6 * u x * ux x * uxx x - 2 * ux x ^ 3)
    (by fun_prop) (by fun_prop) ?_ ?_
  · intro x
    convert (((((h.d0 x).pow 2).const_mul (-3)).mul (h.d3 x)).add
      ((((h.d0 x).const_mul 6).mul (h.d1 x)).mul (h.d2 x))).sub
      (((h.d1 x).pow 3).const_mul 2) using 1
    all_goals first | rfl | (norm_num [Pi.pow_apply]; ring)
  · rw [h.p0, h.p1, h.p2, h.p3]

end

end MigrationGeometry.Drift
