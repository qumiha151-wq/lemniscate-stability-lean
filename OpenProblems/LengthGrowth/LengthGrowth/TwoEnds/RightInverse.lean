import LengthGrowth.TwoEnds.ControlJets

/-! # A uniform right inverse for the two initial linearized constraints -/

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

variable {A : ℝ} {T : ℝ × ℝ → ℝ → ℝ}

structure ControlPair (L A : ℝ) (k : ℝ → ℝ) (T : ℝ × ℝ → ℝ → ℝ) : Prop where
  sub : ∀ z z', T z - T z' = T (z-z')
  smooth : ∀ z, ContDiff ℝ ∞ (T z)
  inside : ∀ z, Inside L (T z)
  columns : ∀ z, observables L (weight L k) (T z) = z
  jets : ∀ z x, ∀ j : ℕ, j ≤ 4 → |iteratedDeriv j (T z) x| ≤ A*‖z‖*L⁻¹

theorem control_pair (l : 1 ≤ L) (u : 0 ≤ B) (v₀ : 0 ≤ N) (d : 0 ≤ D)
    (p : UnitMass L B w) (q : Normalized L N v)
    (j₀ : ContDiff ℝ ∞ w) (j₁ : ContDiff ℝ ∞ v) (s : Sensor L D C (weight L k)) :
    ControlPair L (1+B+(2+D)*N) k (trialChange L C w v) := by
  refine ⟨trial_sub _ _ _ _,trial_smooth j₀ j₁ C,trial_inside p q C,trial_exact p q s,?_⟩
  intro z x j i
  have c : |C| ≤ D+1 := by
    have b := s.size (L/2) ⟨by linarith,by linarith⟩
    rw [s.circle (L/2) ⟨le_rfl,by linarith⟩] at b
    rw [abs_le]
    constructor <;> linarith [abs_le.mp b,abs_le.mp (abs_cos_le_one (L-L/2))]
  have a : |z.1| ≤ ‖z‖ := norm_fst_le z
  have b : |z.2-C*z.1| ≤ (2+D)*‖z‖ := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact (add_le_add (show |z.2| ≤ ‖z‖ from norm_snd_le z)
      (mul_le_mul c a (abs_nonneg _) (by positivity))).trans_eq (by ring)
  have e := zero_lt_one.trans_le l
  apply (trial_jet p q C z x i).trans
  apply (add_le_add (mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ B * L⁻¹))
    (mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ N * L⁻¹))).trans
  linarith only [show 0 ≤ ‖z‖ * L⁻¹ by positivity]

theorem uniform_pair (ha : Matching.Front a) :
    ∃ A : ℝ, 0 < A ∧ ∀ L : ℝ, 1 ≤ L →
      ∃ T, ControlPair L A (truncated a L) T := by
  obtain ⟨B,N,u,v,h⟩ := smooth_controls
  obtain ⟨D,d,g⟩ := truncation_bound ha
  refine ⟨1+B+(2+(2+D))*N,by positivity,fun L l => ?_⟩
  obtain ⟨w,t,p,q,i,j⟩ := h L l
  obtain ⟨C,s⟩ := weight_sensor l (truncated_cont a L) (truncated_flat a l) (g L l)
  exact ⟨_,control_pair l u v (by positivity) p q i j s⟩

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.control_pair
#print axioms LengthGrowth.TwoEnds.uniform_pair
