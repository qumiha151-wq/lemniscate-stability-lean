import LengthGrowth.TwoEnds.NeumannShell

/-! # Bessel inequalities at the nonzero Neumann eigenfrequencies -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}

namespace Neumann

theorem cos_zero_integral {x : ℝ} (hx : x ≠ 0) (hs : Real.sin x = 0) :
    (∫ z in Ioc (0:ℝ) 1, Real.cos (x*z)) = 0 := by
  have hd (z : ℝ) : HasDerivAt (fun y => Real.sin (x*y)) (x * Real.cos (x*z)) z := by
    apply ((hasDerivAt_id' z).const_mul x).sin.congr_deriv
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun z => Real.sin (x*z)) (f' := fun z => x * Real.cos (x*z))
    (a := (0:ℝ)) (b := 1) (fun z _ => hd z) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le zero_le_one,
    mul_one,hs,mul_zero,Real.sin_zero,sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hx

theorem orthogonal {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hcx : Real.sin x = 0) (hcy : Real.sin y = 0) :
    modePair (fun z => Real.sin (x*z)) (fun z => Real.sin (y*z)) =
      (if x = y then 1/2 else 0) ∧
    modePair (fun z => Real.cos (x*z)) (fun z => Real.cos (y*z)) =
      (if x = y then 1/2 else 0) := by
  have hs : Integrable (fun z => Real.sin (x*z) * Real.sin (y*z)) (endMeasure 1) :=
    (read_mem (by fun_prop) _).integrable_mul (read_mem (by fun_prop) _)
  have hc : Integrable (fun z => Real.cos (x*z) * Real.cos (y*z)) (endMeasure 1) :=
    (read_mem (by fun_prop) _).integrable_mul (read_mem (by fun_prop) _)
  have hp := cos_zero_integral (add_pos hx hy).ne' (by simp [Real.sin_add,hcx,hcy])
  have hm : (∫ z in Ioc (0:ℝ) 1, Real.cos ((x-y)*z)) = if x = y then 1 else 0 := by
    split_ifs with h
    · rw [h,← intervalIntegral.integral_of_le zero_le_one]
      simp
    · exact cos_zero_integral (sub_ne_zero.mpr h) (by simp [Real.sin_sub,hcx,hcy])
  simp only [add_mul,Real.cos_add] at hp
  simp only [sub_mul,Real.cos_sub] at hm
  rw [integral_sub hc hs] at hp
  rw [integral_add hc hs] at hm
  unfold modePair
  split_ifs at * <;> constructor <;> linarith

variable {ι : Type*} {f g : ℝ → ℝ}

private theorem pair_inner (hf : MemLp f 2 (endMeasure 1)) (hg : MemLp g 2 (endMeasure 1)) :
    inner ℝ (hf.toLp f) (hg.toLp g) = modePair f g := by
  rw [L2.inner_def,modePair]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  simp only [Real.inner_apply,hx,hy]

/-- Subtract the finite orthogonal projection from f and use the
nonnegativity of the squared norm of the remainder. -/
private theorem bessel_aux (I : Finset ι) (ξ : ι → ℝ) (hin : Set.InjOn ξ ↑I)
    (φ : ι → ℝ → ℝ) (hφ : ∀ i, Continuous (φ i))
    (ho : ∀ i ∈ I, ∀ j ∈ I, modePair (φ i) (φ j) = if ξ i = ξ j then 1/2 else 0)
    (hf : MemLp f 2 (endMeasure 1)) :
    ∑ i ∈ I, (modePair f (φ i))^2 ≤ (endNorm 1 f)^2 / 2 := by
  classical
  let V (i : ι) := (read_mem (hφ i) 1).toLp (φ i)
  let P := ∑ i ∈ I, (2 * modePair f (φ i)) • V i
  have hv (i : ι) (hi : i ∈ I) : inner ℝ P (V i) = modePair f (φ i) := by
    unfold P
    rw [sum_inner,Finset.sum_eq_single_of_mem i hi]
    · rw [real_inner_smul_left,show inner ℝ (V i) (V i) = modePair (φ i) (φ i) from
        pair_inner (read_mem (hφ i) 1) (read_mem (hφ i) 1),ho i hi i hi,if_pos rfl]
      ring
    · intro j hj hji
      rw [real_inner_smul_left,show inner ℝ (V j) (V i) = modePair (φ j) (φ i) from
        pair_inner (read_mem (hφ j) 1) (read_mem (hφ i) 1),ho j hj i hi,
        if_neg (fun he => hji (hin hj hi he)),mul_zero]
  have hp (u : Lp ℝ 2 (endMeasure 1)) (hu : ∀ i ∈ I, inner ℝ u (V i) = modePair f (φ i)) :
      inner ℝ u P = 2 * ∑ i ∈ I, (modePair f (φ i))^2 := by
    unfold P
    rw [inner_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [real_inner_smul_right,hu i hi]
    ring
  have hpp := hp P hv
  rw [real_inner_self_eq_norm_sq] at hpp
  have hn := sq_nonneg ‖hf.toLp f - P‖
  rw [norm_sub_sq_real,hpp,hp _ (fun i _ => pair_inner hf (read_mem (hφ i) 1))] at hn
  rw [endNorm_lp hf]
  linarith

theorem bessel_sin (I : Finset ι) (ξ : ι → ℝ)
    (hξ : ∀ i ∈ I, 0 < ξ i) (hc : ∀ i ∈ I, Real.sin (ξ i) = 0)
    (hin : Set.InjOn ξ ↑I) (hf : MemLp f 2 (endMeasure 1)) :
    ∑ i ∈ I, (modePair f (fun z => Real.sin (ξ i*z)))^2 ≤ (endNorm 1 f)^2 / 2 :=
  bessel_aux I ξ hin (fun i z => Real.sin (ξ i*z)) (by intro; fun_prop)
    (fun i hi j hj => (orthogonal (hξ i hi) (hξ j hj) (hc i hi) (hc j hj)).1) hf

theorem bessel_cos (I : Finset ι) (ξ : ι → ℝ)
    (hξ : ∀ i ∈ I, 0 < ξ i) (hc : ∀ i ∈ I, Real.sin (ξ i) = 0)
    (hin : Set.InjOn ξ ↑I) (hf : MemLp f 2 (endMeasure 1)) :
    ∑ i ∈ I, (modePair f (fun z => Real.cos (ξ i*z)))^2 ≤ (endNorm 1 f)^2 / 2 :=
  bessel_aux I ξ hin (fun i z => Real.cos (ξ i*z)) (by intro; fun_prop)
    (fun i hi j hj => (orthogonal (hξ i hi) (hξ j hj) (hc i hi) (hc j hj)).2) hf


end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.orthogonal
#print axioms LengthGrowth.TwoEnds.Motion.Neumann.bessel_sin
#print axioms LengthGrowth.TwoEnds.Motion.Neumann.bessel_cos
