import LengthGrowth.ActualFlow.RowsWeak
import LengthGrowth.ActualFlow.RowsWeightedNorm
import LengthGrowth.ActualFlow.RowsExtension
noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows

open scoped ContDiff
set_option maxHeartbeats 900000

abbrev Forcing := Lp H 2 half

def recover (η : ℝ) (p : Time D) (t : ℝ) : D := Real.exp (-η*t) • p t

/-- The input g represents the exponentially weighted forcing on positive time.
The derivative v is exhibited on all of ℝ. Its equation and both weighted norms
are asserted on positive time. Only the forcing is extended by zero. -/
def WeightedSolution (A : D →L[ℂ] H) (η C : ℝ) (g : Forcing) (p : Time D) : Prop :=
  (∀ᵐ t ∂half, realD (recover η p t) = recover η p t) ∧
  ∃ v : ℝ → H,
    (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Integrable (fun t => deriv φ t • (recover η p t).val 0) volume ∧
      Integrable (fun t => φ t • v t) volume ∧
      (∫ t, deriv φ t • (recover η p t).val 0) = -(∫ t, φ t • v t)) ∧
    (∀ᵐ t ∂half, v t = Real.exp (-η*t) • g t + A (recover η p t)) ∧
    (∃ (hu : MemLp (fun t => Real.exp (η*t) • recover η p t) 2 half)
       (hv : MemLp (fun t => Real.exp (η*t) • v t) 2 half),
      ‖hu.toLp _‖ + ‖hv.toLp _‖ ≤ C * ‖g‖)

def TimeInverse (A : D →L[ℂ] H) (η : ℝ) : Prop :=
  ∃ (P : Forcing →L[ℝ] Time D) (C : ℝ), 0 < C ∧
    ∀ g : Forcing, (∀ᵐ t ∂half, realH (g t) = g t) → WeightedSolution A η C g (P g)

theorem restrict_solution {A : D →L[ℂ] H} {η : ℝ} {g : Forcing}
    {p : Time D} {f : Time H} (he : Shifted A η f p)
    (hr : ∀ᵐ t ∂volume, realD (p t) = p t)
    (hf : ⇑f =ᵐ[volume] (Ioi (0:ℝ)).indicator ⇑g) (hn : ‖f‖ ≤ ‖g‖)
    {b : ℝ} (hp : ‖p‖ ≤ b * ‖g‖) :
    WeightedSolution A η (1 + (1+‖A‖)*b) g p := by
  let v := fun t : ℝ => Real.exp (-η*t) • (f t + A (p t))
  refine ⟨?_,v,?_,?_,?_⟩
  · filter_upwards [ae_restrict_of_ae hr] with t ht
    rw [recover,map_smul,ht]
  · intro φ hφ hc
    have hz : Continuous (fun t : ℝ => Real.exp (-η*t)) := by fun_prop
    have h0 : MemLp (fun t => (p t).val 0) 2 volume :=
      (coordL 0).comp_memLp' (Lp.memLp p)
    have h1 : MemLp (fun t => f t + A (p t)) 2 volume :=
      (Lp.memLp f).add (A.comp_memLp' (Lp.memLp p))
    have hu := integrable_test h0 ((hφ.continuous_deriv (by simp)).mul hz) hc.deriv.mul_right
    have hv := integrable_test h1 (hφ.continuous.mul hz) hc.mul_right
    simp only [Pi.mul_apply,mul_smul] at hu hv
    refine ⟨hu,hv,?_⟩
    exact unweight A η f p (Lp.memLp f) (Lp.memLp p) he φ hφ hc
  · filter_upwards [ae_restrict_of_ae hf,half_pos] with t ht hpos
    unfold v recover
    rw [ht,indicator_of_mem (show t ∈ Ioi 0 from hpos),smul_add,A.map_smul_of_tower]
  · obtain ⟨h,hh⟩ := norm_right_hand_side A f p (Lp.memLp f) (Lp.memLp p)
    obtain ⟨hu,bu⟩ := weighted_restriction η (Lp.memLp p)
    obtain ⟨hv,bv⟩ := weighted_restriction η h
    rw [Lp.toLp_coeFn,Lp.toLp_coeFn] at hh
    rw [Lp.toLp_coeFn] at bu
    refine ⟨hu,hv,?_⟩
    refine (add_le_add bu (bv.trans hh)).trans ?_
    linarith only [hp,hn,mul_le_mul_of_nonneg_left hp (norm_nonneg A)]

theorem real_half_solver {A : D →L[ℂ] H} (ha : PreservesReal A) {η : ℝ}
    (T : Time H →L[ℂ] Time D) (ht : ∀ g : Time H, Shifted A η g (T g)) :
    TimeInverse A η := by
  obtain ⟨Z,hZ,hz⟩ := zero_extension H
  obtain ⟨P,hP⟩ := projected_solver ha T ht
  let Q := P.comp (Z.restrictScalars ℝ)
  refine ⟨Q,1+(1+‖A‖)*‖Q‖,by positivity,fun g hg => ?_⟩
  obtain ⟨he,hr⟩ := hP (Z g) (extend_real g (Z g) hg (hz g))
  have hn := (Z.le_opNorm g).trans (mul_le_of_le_one_left (norm_nonneg g) hZ)
  exact restrict_solution he hr (hz g) hn (Q.le_opNorm g)

end LengthGrowth.RotatingFront.Rows

#print axioms LengthGrowth.RotatingFront.Rows.real_half_solver
