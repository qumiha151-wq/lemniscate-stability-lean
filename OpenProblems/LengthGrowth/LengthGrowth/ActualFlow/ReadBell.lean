import LengthGrowth.ActualFlow.ReadSmallBall
import LengthGrowth.ActualFlow.ReadSlope

/-! A common bound on three spatial L² norms and the two pointwise
lower derivatives. The constant works for every response in the ball
and for every difference of responses. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 750000

structure Bell (L δ : ℝ) (W V Z : ℝ → ℝ) : Prop where
  w : endNorm L W ≤ δ
  v : endNorm L V ≤ δ
  z : endNorm L Z ≤ δ
  pw : ∀ x ∈ Icc 0 L, |W x| ≤ δ
  pv : ∀ x ∈ Icc 0 L, |V x| ≤ δ

theorem Bell.mono {L δ ε : ℝ} {W V Z : ℝ → ℝ} (h : Bell L δ W V Z) (he : δ ≤ ε) :
    Bell L ε W V Z :=
  ⟨h.w.trans he,h.v.trans he,h.z.trans he,fun x hx => (h.pw x hx).trans he,
    fun x hx => (h.pv x hx).trans he⟩

namespace ReadFamily

variable {a : Profile} {R D η K M N J ρ F T : ℝ}
  (S : ReadFamily a R D η K M N J ρ F T) {g j : Forcing}

theorem bell (hg : readBall a R D η K M N J ρ g) :
    ∀ᵐ t ∂half, Bell (lengthAt R a.w t) (S.amount g * Real.exp (-η*t))
      (S.u g t) (S.ux g t) (S.init.P.upper g 0 t) := by
  have d := S.domain
  have h := d.bounds S.init.modes
  have hs := d.small hg
  filter_upwards [half_pos,S.init.P.upper_bound h g hs] with t ht hz
  have e : readFactor M N S.init.C *
      (2*K*(‖g‖ + |position R (truncated a R)| / Real.sqrt R)) * Real.exp (-η*t) ≤
      S.amount g * Real.exp (-η*t) := by
    have hn := mul_nonneg (S.nonneg g) (Real.exp_pos (-η*t)).le
    unfold amount readAmount readCost at hn ⊢
    linarith only [hn]
  exact ⟨(S.init.P.path_bound h g hs ht.le 0).trans e,
    (S.init.P.path_bound h g hs ht.le 1).trans e, hz.trans e,
    fun _ hx => S.init.P.path_point h g hs ht.le hx,
    fun _ hx => S.init.P.slope_point h g hs ht.le hx⟩

theorem bell_difference (hg : readBall a R D η K M N J ρ g)
    (hj : readBall a R D η K M N J ρ j) :
    ∀ᵐ t ∂half, Bell (lengthAt R a.w t) (readCost K M N S.init.C * ‖g-j‖ * Real.exp (-η*t))
      (S.u g t-S.u j t) (S.ux g t-S.ux j t) (S.init.P.upper g 0 t-S.init.P.upper j 0 t) := by
  have d := S.domain
  have h := d.bounds S.init.modes
  have hs := d.small hg
  have hu := d.small hj
  filter_upwards [half_pos,S.init.P.upper_difference h g j hs hu] with t ht hz
  have e : readFactor M N S.init.C * (2*K*‖g-j‖) * Real.exp (-η*t) ≤
      readCost K M N S.init.C * ‖g-j‖ * Real.exp (-η*t) := by
    have hc := h.cost_pos d.cost S.init.C
    have hn : 0 ≤ readCost K M N S.init.C * ‖g-j‖ * Real.exp (-η*t) := by positivity
    unfold readCost at hn ⊢
    linarith only [hn]
  exact ⟨(S.init.P.path_difference h g j hs hu ht.le 0).trans e,
    (S.init.P.path_difference h g j hs hu ht.le 1).trans e, hz.trans e,
    fun _ hx => S.init.P.path_point_lip h g j hs hu ht.le hx,
    fun _ hx => S.init.P.slope_point_lip h g j hs hu ht.le hx⟩

theorem bell_ball (ha : Matching.Front a) (hw : 0 < a.w) (hD : 0 < D)
    (η K M N J ρ F T : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ R : ℝ in atTop, ∀ S : ReadFamily a R D η K M N J ρ F T,
      ∀ g j : Forcing, ‖g‖ ≤ 1/R → ‖j‖ ≤ 1/R → ∀ᵐ t ∂half,
        Bell (lengthAt R a.w t) (B/R * Real.exp (-η*t))
          (S.u g t) (S.ux g t) (S.init.P.upper g 0 t) ∧
        Bell (lengthAt R a.w t) (B/R * Real.exp (-η*t))
          (S.u j t) (S.ux j t) (S.init.P.upper j 0 t) ∧
        Bell (lengthAt R a.w t) (B*‖g-j‖ * Real.exp (-η*t))
          (S.u g t-S.u j t) (S.ux g t-S.ux j t) (S.init.P.upper g 0 t-S.init.P.upper j 0 t) := by
  let C := |readCost K M N (3+J)|
  refine ⟨C+1,by unfold C; positivity,?_⟩
  filter_upwards [small_ball ha hw hD η K M N J ρ F T zero_lt_one] with R h S g j hg hj
  obtain ⟨hr,hz,_⟩ := h S
  have ball {f : Forcing} (hf : ‖f‖ ≤ 1/R) : readBall a R D η K M N J ρ f :=
    (mul_le_mul_of_nonneg_left hf (Real.sqrt_nonneg _)).trans hr
  have hc : readCost K M N S.init.C ≤ C :=
    (S.domain.cost_le S.init.center).trans (le_abs_self _)
  have hb {f : Forcing} (hf : ‖f‖ ≤ 1/R) : S.amount f ≤ (C+1)/R := by
    have e : S.amount f = readCost K M N S.init.C * ‖f‖ + S.amount 0 := by
      rw [amount,amount,readAmount,readAmount,norm_zero,zero_add,mul_add]
    rw [e]
    exact (add_le_add (mul_le_mul hc hf (norm_nonneg _) (abs_nonneg _)) hz).trans_eq (by ring)
  filter_upwards [S.bell (ball hg),S.bell (ball hj),S.bell_difference (ball hg) (ball hj)]
    with t ht hu hd
  have he := (Real.exp_pos (-η*t)).le
  exact ⟨ht.mono (mul_le_mul_of_nonneg_right (hb hg) he),
    hu.mono (mul_le_mul_of_nonneg_right (hb hj) he),
    hd.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hc.trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)) he)⟩

#print axioms bell
#print axioms bell_difference
#print axioms bell_ball

end ReadFamily
end LengthGrowth.RotatingFront.Rows.Join
