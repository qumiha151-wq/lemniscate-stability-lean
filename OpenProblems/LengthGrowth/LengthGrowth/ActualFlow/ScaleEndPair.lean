import LengthGrowth.ActualFlow.ScaleEndMain

/-! Cauchy control of the difference between two endpoint integrands
with the same unknowns but different background coefficients. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching

variable {L A : ℝ} {u v f g : ℝ → ℝ}

theorem end_norm_add (hf : MemLp f 2 (endMeasure L)) (hg : MemLp g 2 (endMeasure L)) :
    endNorm L (f+g) ≤ endNorm L f + endNorm L g := by
  rw [endNorm_lp (hf.add hg),MemLp.toLp_add,endNorm_lp hf,endNorm_lp hg]
  exact norm_add_le _ _

theorem end_pair (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hu : MemLp u 2 (endMeasure L)) (hv : MemLp v 2 (endMeasure L))
    (hf : Integrable f (endMeasure L)) (hg : Integrable g (endMeasure L))
    (h : ∀ᵐ x ∂endMeasure L, |f x - g x| ≤ A * (|u x| + |v x| + (v x)^2)) :
    |(∫ x in (0:ℝ)..L, f x) - (∫ x in (0:ℝ)..L, g x)| ≤ A *
      ((Real.sqrt L + endNorm L v) * (endNorm L u + endNorm L v)) := by
  let e : ℝ → ℝ := fun _ => 1
  let p : ℝ → ℝ := fun x => |u x|
  let q : ℝ → ℝ := fun x => |v x|
  have he : MemLp e 2 (endMeasure L) := memLp_const _
  have hp : MemLp p 2 (endMeasure L) := by simpa only [Real.norm_eq_abs] using hu.norm
  have hq : MemLp q 2 (endMeasure L) := by simpa only [Real.norm_eq_abs] using hv.norm
  have h₁ := end_norm_add he hq
  have h₂ := end_norm_add hp hq
  have he' : endNorm L e = Real.sqrt L := by
    rw [endNorm, ← intervalIntegral.integral_of_le hL]
    simp [e]
  have hp' : endNorm L p = endNorm L u := by simp only [p,endNorm,sq_abs]
  have hq' : endNorm L q = endNorm L v := by simp only [q,endNorm,sq_abs]
  rw [he',hq'] at h₁
  rw [hp',hq'] at h₂
  rw [intervalIntegral.integral_of_le hL,intervalIntegral.integral_of_le hL,← integral_sub hf hg]
  refine abs_integral_le_integral_abs.trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (Real.sqrt_nonneg _)
      ((Real.sqrt_nonneg _).trans h₁)) hA))
  refine (end_integral_bound (F := fun x => f x - g x) hA (hf.sub hg).1
    (he.add hq) (hp.add hq) ?_).2
  filter_upwards [h] with x hx
  refine hx.trans (mul_le_mul_of_nonneg_left ?_ hA)
  change |u x| + |v x| + (v x)^2 ≤ (1 + |v x|)*(|u x| + |v x|)
  linarith [mul_nonneg (abs_nonneg (u x)) (abs_nonneg (v x)), sq_abs (v x)]

def endTermAt (a : Profile) (L b : ℝ) (u v : ℝ → ℝ) (x : ℝ) :=
  let k := truncated a (L+b)
  let m := stretch L b
  endpointTerm m (k (m*x)) (deriv k (m*x)) (u x) (v x)

theorem endTermAt_integrable (a : Profile) (b : ℝ) (hL : 0 ≤ L)
    (hu : ContinuousOn u (Icc 0 L)) (hv : MemLp v 2 (endMeasure L)) :
    Integrable (endTermAt a L b u v) (endMeasure L) := by
  rw [← uIcc_of_le hL] at hu
  have hs := (memLp_two_iff_integrable_sq hv.1).mp hv
  have ht := hv.integrable (by norm_num)
  unfold endMeasure at hs ht ⊢
  rw [← uIoc_of_le hL] at hs ht ⊢
  exact intervalIntegrable_iff.mp (endpoint_integrable (stretch L b)
    ((truncated_smooth a (L+b)).of_le (by simp)) hu (intervalIntegrable_iff.mpr ht)
    (intervalIntegrable_iff.mpr hs))

theorem driftEnd_integral (a : Profile) {b : ℝ} (hL : 2 ≤ L) (hb : |b| ≤ 1/2)
    (hu : ContinuousOn u (Icc 0 L)) (hv : MemLp v 2 (endMeasure L))
    (hd : ∀ᵐ x ∂endMeasure L, HasDerivAt u (v x) x) (he : HasDerivAt u 0 L) :
    driftEnd a L b u = G (truncated a (L+b)) (L+b) +
      ∫ x in (0:ℝ)..L, endTermAt a L b u v x := by
  have h₁ : 1 ≤ L := by linarith
  have h₀ := zero_le_one.trans h₁
  have hs : 1 ≤ stretch L b * L := by rw [stretch_mul h₁]; linarith [(abs_le.mp hb).1]
  rw [← uIcc_of_le h₀] at hu
  unfold endMeasure at hv hd
  rw [← uIoc_of_le h₀] at hv hd
  have hh := velocity_endpoint_weak a (stretch_pos h₁ hb) hs hu hv hd he
  dsimp only at hh
  rw [stretch_mul h₁] at hh
  rw [driftEnd,restore_eq]
  exact hh

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.end_pair
#print axioms LengthGrowth.RotatingFront.Rows.Join.endTermAt_integrable
#print axioms LengthGrowth.RotatingFront.Rows.Join.driftEnd_integral
