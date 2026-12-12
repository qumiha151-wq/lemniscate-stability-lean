import LengthGrowth.ActualFlow.BellRate
import LengthGrowth.ActualFlow.ReadSpeed

/-! The length derivative of the truncation along actual moving paths.
The multiplier is the physical endpoint drift. Its differences are
exactly the negatives of the length velocity differences. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000

theorem rateTail_cont (a : Profile) (L b : ℝ) : Continuous (rateTail a L b) := by
  have hχ : Continuous (deriv χ) := by
    rw [← iteratedDeriv_one]
    exact (contDiff_infty.mp χ_smooth 1).continuous_iteratedDeriv' 1
  have hk := a.smooth.1.continuous
  unfold rateTail rate
  fun_prop

namespace ReadFamily

variable {a : Profile} {R D η K M N J ρ F T : ℝ}
  (S : ReadFamily a R D η K M N J ρ F T)

def ratePart (g : Forcing) (t x : ℝ) :=
  driftEnd a (lengthAt R a.w t) (S.offset g t) (S.u g t) *
    rateTail a (lengthAt R a.w t) (S.offset g t) x

theorem ratePart_cont (g : Forcing) (t : ℝ) : Continuous (S.ratePart g t) :=
  continuous_const.mul (rateTail_cont _ _ _)

theorem ratePart_mem (g : Forcing) (t : ℝ) :
    MemLp (S.ratePart g t) 2 (endMeasure (lengthAt R a.w t)) :=
  read_mem (S.ratePart_cont g t) _

theorem ratePart_eq (g : Forcing) (t x : ℝ) :
    S.ratePart g t x = -(S.speed g t + a.w)*rateTail a (lengthAt R a.w t) (S.offset g t) x := by
  unfold ratePart speed selectedRate lengthVelocity lengthRate offset
  rw [sub_add_cancel,neg_neg]

private theorem rate_product {s r ω u v B A P d e : ℝ}
    (hB : 0 < B) (hA : 0 < A) (hP : 0 ≤ P) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hs : |s| ≤ 1) (hr : |r| ≤ 1) (hk : |s-r| ≤ B*d)
    (hu : |u| ≤ A*e) (hv : |u-v| ≤ A*e*(P*d)) :
    let C := (B + (1+|ω|)*(1+P))*A
    |-(s+ω)*u| ≤ C*e ∧ |-(s+ω)*u - -(r+ω)*v| ≤ C*e*d := by
  dsimp only
  have hs' := (abs_add_le s ω).trans (add_le_add hs le_rfl)
  have hr' := (abs_add_le r ω).trans (add_le_add hr le_rfl)
  have hp : 0 ≤ (1+|ω|)*P := by positivity
  constructor
  · rw [abs_mul,abs_neg]
    refine (mul_le_mul hs' hu (abs_nonneg _) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hA.le) he
  rw [show -(s+ω)*u - -(r+ω)*v = -(s-r)*u + -(r+ω)*(u-v) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_neg,abs_neg]
  refine (add_le_add (mul_le_mul hk hu (abs_nonneg _) (by positivity))
    (mul_le_mul hr' hv (abs_nonneg _) (by positivity))).trans ?_
  linarith only [show 0 ≤ (1+|ω|)*A*e*d by positivity]

theorem rate_ball (ha : Matching.Front a) (hw : 0 < a.w) (hD : 0 < D) (hη : 0 < η)
    (K M N J ρ F T : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop, ∀ S : ReadFamily a R D η K M N J ρ F T,
      ∀ g j : Forcing, ‖g‖ ≤ 1/R → ‖j‖ ≤ 1/R → ∀ᵐ t ∂half,
        ∀ x ∈ Icc 0 (lengthAt R a.w t),
          |S.ratePart g t x| ≤ C*Real.exp (-(1/64)*lengthAt R a.w t) ∧
          |S.ratePart g t x - S.ratePart j t x| ≤
            C*Real.exp (-(1/64)*lengthAt R a.w t)*(Real.sqrt R * ‖g-j‖) := by
  obtain ⟨B,hB,hs⟩ := speed_ball ha hw hD hη K M N J ρ F T
  obtain ⟨A,hA,he⟩ := rateTail_estimate ha
  let P := |sensitivity D a.w η K M N J|
  have hP : 0 ≤ P := abs_nonneg _
  refine ⟨(B + (1+|a.w|)*(1+P))*A,by positivity,?_⟩
  filter_upwards [small_ball ha hw hD η K M N J ρ F T zero_lt_one,
    hs 1 zero_lt_one] with R h k S g j hg hj
  have ball {f : Forcing} (hf : ‖f‖ ≤ 1/R) : readBall a R D η K M N J ρ f :=
    (mul_le_mul_of_nonneg_left hf (Real.sqrt_nonneg _)).trans (h S).1
  obtain ⟨hu,hv⟩ := k S
  filter_upwards [hu g hg,hu j hj,hv g j hg hj] with t ht ht' hj'
  have hp : |S.offset g t - S.offset j t| ≤ P * (Real.sqrt R * ‖g-j‖) :=
    ((S.lip (ball hg) (ball hj)).2 t).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  intro x hx
  obtain ⟨hz,hz'⟩ := he (S.domain.ready.long t) ((S.law (ball hg)).small t)
    ((S.law (ball hj)).small t) x hx
  rw [S.ratePart_eq,S.ratePart_eq]
  exact rate_product hB hA hP (by positivity) (Real.exp_pos _).le ht ht' hj' hz
    (hz'.trans (mul_le_mul_of_nonneg_left hp (by positivity)))

#print axioms ratePart_cont
#print axioms ratePart_mem
#print axioms rate_ball

end ReadFamily
end LengthGrowth.RotatingFront.Rows.Join
