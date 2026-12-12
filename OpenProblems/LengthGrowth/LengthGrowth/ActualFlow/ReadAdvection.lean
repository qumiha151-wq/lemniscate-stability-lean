import LengthGrowth.ActualFlow.ReadTransport
import LengthGrowth.ActualFlow.ReadSmallBall
import LengthGrowth.ActualFlow.ReadSpeed

/-! The affine velocity is uniformly small on the shrinking forcing ball.
The Lipschitz constant for the scaled norm is independent of the length. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join.ReadFamily

set_option maxHeartbeats 750000

variable {a : Profile} {R D η K M N J ρ F T : ℝ}
  (S : ReadFamily a R D η K M N J ρ F T) {g j : Forcing} {t x : ℝ}

theorem advection_eq (g : Forcing) (t x : ℝ) :
    S.advection g t x = endRate (lengthAt R a.w t) (S.offset g t) a.w
      (-(S.speed g t + a.w)) x := by
  unfold advection speed selectedRate lengthVelocity lengthRate offset
  rw [sub_add_cancel, neg_neg]

theorem advection_bound (hg : readBall a R D η K M N J ρ g)
    (hx : x ∈ Icc 0 (lengthAt R a.w t)) :
    |S.advection g t x| ≤ 2 * (|S.speed g t| + |a.w| * |S.offset g t|) := by
  have hl : 1 ≤ lengthAt R a.w t := (by norm_num : (1:ℝ) ≤ 2).trans (S.domain.ready.long t)
  rw [S.advection_eq]
  refine (endRate_bound hl ((S.law hg).small t) hx _ _).trans ?_
  rw [show -(S.speed g t + a.w) + a.w = -S.speed g t by ring, abs_neg]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (div_le_self (abs_nonneg _) hl) (abs_nonneg _))) (by norm_num)

theorem advection_lip (hg : readBall a R D η K M N J ρ g)
    (hj : readBall a R D η K M N J ρ j) (hs : |S.speed j t| ≤ 1)
    (hx : x ∈ Icc 0 (lengthAt R a.w t)) :
    |S.advection g t x - S.advection j t x| ≤
      2*|S.speed g t - S.speed j t| +
      4*(1+|a.w|) * (|sensitivity D a.w η K M N J| * (Real.sqrt R * ‖g-j‖)) := by
  have hl : 1 ≤ lengthAt R a.w t := (by norm_num : (1:ℝ) ≤ 2).trans (S.domain.ready.long t)
  rw [S.advection_eq,S.advection_eq]
  refine (endRate_lip hl ((S.law hg).small t) ((S.law hj).small t) hx _ _ _).trans ?_
  rw [show -(S.speed g t + a.w) - -(S.speed j t + a.w) = -(S.speed g t - S.speed j t)
    by ring, abs_neg, abs_neg]
  have hi := (abs_add_le (S.speed j t) a.w).trans (add_le_add hs le_rfl)
  have hd := ((S.lip hg hj).2 t).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  exact add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_left hi (by norm_num))
    ((div_le_self (abs_nonneg _) hl).trans hd) (by positivity) (by positivity))

theorem advection_ball (ha : Matching.Front a) (hw : 0 < a.w) (hD : 0 < D) (hη : 0 < η)
    (K M N J ρ F T : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop,
      ∀ S : ReadFamily a R D η K M N J ρ F T,
        (∀ g : Forcing, ‖g‖ ≤ 1/R → ∀ᵐ t ∂half, ∀ x ∈ Icc 0 (lengthAt R a.w t),
          |S.advection g t x| ≤ ε) ∧
        ∀ g j : Forcing, ‖g‖ ≤ 1/R → ‖j‖ ≤ 1/R →
          ∀ᵐ t ∂half, ∀ x ∈ Icc 0 (lengthAt R a.w t),
            |S.advection g t x - S.advection j t x| ≤ B * (Real.sqrt R * ‖g-j‖) := by
  obtain ⟨B,hB,hs⟩ := speed_ball ha hw hD hη K M N J ρ F T
  refine ⟨2*B + 4*(1+|a.w|)*|sensitivity D a.w η K M N J|,by positivity,fun ε hε => ?_⟩
  let δ := min 1 (ε / (2*(1+|a.w|)))
  have hδ : 0 < δ := by unfold δ; positivity
  have he : 2 * (δ + |a.w| * δ) ≤ ε := by
    rw [show 2 * (δ + |a.w| * δ) = δ * (2*(1+|a.w|)) by ring]
    exact (le_div_iff₀ (by positivity : 0 < 2*(1+|a.w|))).mp (min_le_right _ _)
  filter_upwards [small_ball ha hw hD η K M N J ρ F T hδ, hs δ hδ] with R h k S
  obtain ⟨hrad,_,hb⟩ := h S
  obtain ⟨hu,hv⟩ := k S
  have ball {g : Forcing} (hg : ‖g‖ ≤ 1/R) : readBall a R D η K M N J ρ g :=
    (mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg _)).trans hrad
  constructor
  · intro g hg
    filter_upwards [hu g hg] with t ht
    intro x hx
    have hz : |S.offset g t| ≤ δ :=
      (le_add_of_nonneg_right (Real.exp_pos _).le).trans ((hb g hg).2 t)
    exact (S.advection_bound (ball hg) hx).trans
      ((mul_le_mul_of_nonneg_left (add_le_add ht (mul_le_mul_of_nonneg_left hz
        (abs_nonneg _))) (by norm_num : (0:ℝ) ≤ 2)).trans he)
  intro g j hg hj
  filter_upwards [hu j hj,hv g j hg hj] with t ht hd
  intro x hx
  exact (S.advection_lip (ball hg) (ball hj) (ht.trans (min_le_left _ _)) hx).trans
    ((add_le_add (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2)) le_rfl).trans_eq
      (by ring))

#print axioms advection_bound
#print axioms advection_lip
#print axioms advection_ball

end LengthGrowth.RotatingFront.Rows.Join.ReadFamily
