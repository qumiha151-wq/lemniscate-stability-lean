import LengthGrowth.ActualFlow.EndControl
import LengthGrowth.ActualFlow.SeedSmall

/-! Smallness on the entire time half-line. The threshold on the
perturbation is independent of the initial length. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching

variable {a : Profile} {R D : ℝ}

def lengthInput (a : Profile) (R : ℝ) (u v : ℝ → ℝ → ℝ) (t : ℝ) :=
  endSize (lengthAt R a.w t) (u t) (v t)

def lengthBound (a : Profile) (R D : ℝ) (u v : ℝ → ℝ → ℝ) (t : ℝ) :=
  endBudget a D (lengthAt R a.w t) (u t) (v t)

theorem end_tail_integral (ha : Matching.Front a) (hw : 0 < a.w) (hD : 0 < D) :
    ∃ T : ℝ, 0 < T ∧ ∀ R : ℝ, 1 ≤ R →
      Integrable (fun t => endTail a D (lengthAt R a.w t)) half ∧
      (∫ t, endTail a D (lengthAt R a.w t) ∂half) ≤ T * Real.exp (-(1/128)*R) := by
  obtain ⟨J,hJ,hj⟩ := firstLength_integrable ha hw
  have hc : 0 < a.w/128 := by positivity
  refine ⟨J + D/(a.w/128),by positivity,fun R hr => ?_⟩
  obtain ⟨hi,hb⟩ := hj R hr
  let g := fun t => D * Real.exp (-(1/128)*lengthAt R a.w t)
  have he : g =ᵐ[half] (fun t => D * Real.exp (-(1/128)*R) * Real.exp (-(a.w/128)*t)) := by
    filter_upwards [half_pos] with t ht
    rw [mul_assoc D, ← Real.exp_add]
    unfold g lengthAt
    rw [max_eq_left ht.le]
    congr 2
    ring
  have hg : Integrable g half := ((integrableOn_exp_mul_Ioi
    (neg_lt_zero.mpr hc) 0).const_mul (D * Real.exp (-(1/128)*R))).congr he.symm
  have hg' : (∫ t, g t ∂half) = D/(a.w/128) * Real.exp (-(1/128)*R) := by
    rw [integral_congr_ae he,integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hc),
      mul_zero,Real.exp_zero]
    ring
  refine ⟨hi.add hg,?_⟩
  unfold endTail
  rw [integral_add hi hg, add_mul]
  exact add_le_add hb hg'.le

structure EndReady (a : Profile) (R D : ℝ) : Prop where
  control : EndControl a D
  speed : 0 < a.w
  start : 2 ≤ R
  bound : ∀ {u v : ℝ → ℝ → ℝ}, Integrable (lengthInput a R u v) half →
    (∫ t, lengthInput a R u v t ∂half) ≤ 1/(8*D) →
      Integrable (lengthBound a R D u v) half ∧
      (∫ t, lengthBound a R D u v t ∂half) ≤ 1/4

theorem EndReady.long (H : EndReady a R D) (t : ℝ) : 2 ≤ lengthAt R a.w t :=
  H.start.trans (le_add_of_nonneg_right (mul_nonneg H.speed.le (le_max_right _ _)))

theorem end_ready (ha : Matching.Front a) (hw : 0 < a.w) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ R : ℝ in atTop, EndReady a R D := by
  obtain ⟨D,hD⟩ := end_control ha
  have hp := hD.pos
  obtain ⟨T,hT,ht⟩ := end_tail_integral ha hw hp
  refine ⟨D,hp,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),
    seed_length_small (show 0 < 4*T by positivity)] with R hR hr
  obtain ⟨hi,hb⟩ := ht R (by linarith)
  refine ⟨hD,hw,hR,?_⟩
  intro u v hf hg
  refine ⟨hi.add (hf.const_mul D),?_⟩
  have h₀ : D * (∫ t, lengthInput a R u v t ∂half) ≤ 1/8 :=
    (mul_le_mul_of_nonneg_left hg hp.le).trans_eq (by field_simp)
  change (∫ t, endTail a D (lengthAt R a.w t) + D * lengthInput a R u v t ∂half) ≤ _
  rw [integral_add hi (hf.const_mul D),integral_const_mul]
  linarith


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.end_tail_integral
#print axioms LengthGrowth.RotatingFront.Rows.Join.end_ready
