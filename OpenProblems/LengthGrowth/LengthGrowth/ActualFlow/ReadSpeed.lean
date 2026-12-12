import LengthGrowth.ActualFlow.ReadSmallBall

/-! Uniform pointwise control of the speed of the length correction on
the ball of radius 1/R. Only an almost everywhere bound is needed for
multiplication of the recovered fields on positive time. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join.ReadFamily

set_option maxHeartbeats 750000

variable {a : Profile} {R D η K M N J ρ F T : ℝ}

theorem speed_weight {ω t P : ℝ} (hw : 0 < ω) (hη : 0 < η)
    (hR : 1 ≤ R) (ht : 0 ≤ t) (hP : 0 ≤ P) :
    (Real.sqrt (lengthAt R ω t) + 2) * (P * Real.exp (-η*t)) ≤
      (3 + ω/η) * (Real.sqrt R * P) := by
  have hs := Real.one_le_sqrt.mpr hR
  have hp := mul_nonneg hw.le ht
  have h := mul_le_mul_of_nonneg_right hs hp
  have h₁ : Real.sqrt (R + ω*t) ≤ Real.sqrt R + ω*t := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt (zero_le_one.trans hR)]
    linarith [sq_nonneg (ω*t)]
  have hr : Real.sqrt (lengthAt R ω t) + 2 ≤ Real.sqrt R * (3 + ω*t) := by
    rw [lengthAt, max_eq_left ht]
    linarith
  have he : 3 + ω*t ≤ (3 + ω/η) * Real.exp (η*t) := by
    have h₂ : ω*t ≤ ω/η * Real.exp (η*t) := by
      rw [show ω*t = ω/η * (η*t) by field_simp]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (η*t)]) (by positivity)
    linarith [Real.one_le_exp_iff.mpr (show 0 ≤ η*t by positivity)]
  refine (mul_le_mul_of_nonneg_right (hr.trans
    (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg R))) (by positivity :
      0 ≤ P * Real.exp (-η*t))).trans_eq ?_
  rw [neg_mul,Real.exp_neg]
  field_simp

variable (S : ReadFamily a R D η K M N J ρ F T) {g j : Forcing}

private theorem one (hg : readBall a R D η K M N J ρ g) :
    ∀ᵐ t ∂half, endNorm (lengthAt R a.w t) (S.ux g t) ≤ 1 :=
  (S.path hg).one S.domain.weight (S.nonneg _) (S.domain.ready.unit (S.nonneg _) (S.enters hg))

private theorem small_budget {A δ : ℝ} (hA : 0 < A)
    (hi : ∀ t : ℝ, 0 ≤ t → |lengthRate a (lengthAt R a.w t) 0 0| ≤
      A * Real.exp (-(1/128)*R) * Real.exp (-(a.w/128)*t))
    (hg : readBall a R D η K M N J ρ g) (hs : Real.sqrt R * S.amount g ≤ δ)
    (hn : ∀ t, nearScale (lengthAt R a.w t) (S.offset g t) ≤ δ) :
    ∀ᵐ t ∂half, endBudget a D (lengthAt R a.w t) (S.u g t) (S.ux g t) ≤
      (A+D+D*(3+a.w/η))*δ := by
  have d := S.domain
  have hw := d.ready.speed
  have hη := d.weight
  have hD := d.ready.control.pos
  have he : Real.exp (-(1/128)*R) ≤ δ := by
    have ht := (le_add_of_nonneg_left (abs_nonneg _)).trans (hn 0)
    simpa only [lengthAt, max_self, mul_zero, add_zero] using ht
  filter_upwards [S.one hg,(S.path hg).bound,half_pos] with t hv hu ht
  have hb : |lengthRate a (lengthAt R a.w t) 0 0| ≤ A * δ :=
    (hi t ht.le).trans ((mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by positivity)) ht.le))).trans (mul_le_mul_of_nonneg_left he hA.le))
  have hx := (le_add_of_nonneg_left (abs_nonneg _)).trans (hn t)
  have hy : endSize (lengthAt R a.w t) (S.u g t) (S.ux g t) ≤ (3+a.w/η)*δ :=
    (mul_le_mul (add_le_add le_rfl (hv.trans (by norm_num))) hu
      (add_nonneg (endNorm_nonneg _ _) (endNorm_nonneg _ _))
      (by positivity : 0 ≤ Real.sqrt (lengthAt R a.w t)+2)).trans
      ((speed_weight hw hη d.long ht.le (S.nonneg g)).trans
        (mul_le_mul_of_nonneg_left hs (by positivity)))
  exact (add_le_add (add_le_add hb (mul_le_mul_of_nonneg_left hx hD.le))
    (mul_le_mul_of_nonneg_left hy hD.le)).trans_eq (by ring)

private theorem speed_by_budget (hg : readBall a R D η K M N J ρ g) :
    ∀ᵐ t ∂half, |S.speed g t| ≤
      3/2 * endBudget a D (lengthAt R a.w t) (S.u g t) (S.ux g t) := by
  have H := S.domain.ready
  have hb := S.law hg
  filter_upwards [(S.path hg).slices] with t ht
  have hu := H.control.zero (H.long t) ht
  have hv := H.control.lip (H.long t) (hb.small t) (by norm_num : |(0:ℝ)| ≤ 1/2) ht
  rw [sub_zero] at hv
  have hj := hv.trans (mul_le_mul_of_nonneg_left (hb.small t)
    (endBudget_nonneg a H.control.pos _ _ _))
  have hm := abs_add_le (lengthRate a (lengthAt R a.w t) (S.offset g t) (S.u g t) -
    lengthRate a (lengthAt R a.w t) 0 (S.u g t)) (lengthRate a (lengthAt R a.w t) 0 (S.u g t))
  rw [sub_add_cancel] at hm
  exact hm.trans ((add_le_add hj hu).trans_eq (by ring))

private theorem speed_diff (hg : readBall a R D η K M N J ρ g)
    (hj : readBall a R D η K M N J ρ j)
    (hb : ∀ᵐ t ∂half, endBudget a D (lengthAt R a.w t) (S.u j t) (S.ux j t) ≤ 1) :
    ∀ᵐ t ∂half, |S.speed g t - S.speed j t| ≤
      (D*(3+a.w/η)*readCost K M N (3+J) + sensitivity D a.w η K M N J) *
        (Real.sqrt R * ‖g-j‖) := by
  have d := S.domain
  have H := d.ready
  have hu := d.bounds S.init.modes
  have hc := hu.cost_pos d.cost (3+J)
  filter_upwards [half_pos,S.one hg,S.one hj,(S.path hg).slices,
    (S.path hj).slices,hb] with t ht hv hz hs hk he
  have hf := (S.init.P.path_lip hu g j (d.small hg) (d.small hj) ht.le).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (d.cost_le S.init.center)
      (norm_nonneg _)) (Real.exp_pos _).le)
  have hd : endDist (lengthAt R a.w t) (S.u g t) (S.ux g t) (S.u j t) (S.ux j t) ≤
      (3+a.w/η) * (Real.sqrt R * (readCost K M N (3+J) * ‖g-j‖)) :=
    (mul_le_mul (by linarith : Real.sqrt (lengthAt R a.w t) + endNorm (lengthAt R a.w t) (S.ux g t) +
        endNorm (lengthAt R a.w t) (S.ux j t) ≤ Real.sqrt (lengthAt R a.w t) + 2)
      hf (add_nonneg (endNorm_nonneg _ _) (endNorm_nonneg _ _)) (by positivity)).trans
      (speed_weight H.speed d.weight d.long ht.le (by positivity))
  have hr := (mul_le_of_le_one_left (abs_nonneg _) he).trans ((S.lip hg hj).2 t)
  exact (H.control.mixed (H.long t) ((S.law hg).small t) ((S.law hj).small t) hs hk).trans
    ((add_le_add (mul_le_mul_of_nonneg_left hd H.control.pos.le) hr).trans_eq (by ring))

theorem speed_ball (ha : Matching.Front a) (hw : 0 < a.w) (hD : 0 < D) (hη : 0 < η)
    (K M N J ρ F T : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop,
      ∀ S : ReadFamily a R D η K M N J ρ F T,
        (∀ g : Forcing, ‖g‖ ≤ 1/R → ∀ᵐ t ∂half, |S.speed g t| ≤ ε) ∧
        ∀ g j : Forcing, ‖g‖ ≤ 1/R → ‖j‖ ≤ 1/R →
          ∀ᵐ t ∂half, |S.speed g t - S.speed j t| ≤ B * (Real.sqrt R * ‖g-j‖) := by
  let B := D*(3+a.w/η)*readCost K M N (3+J) + sensitivity D a.w η K M N J
  refine ⟨|B|+1,by positivity,fun ε hε => ?_⟩
  obtain ⟨A,hA,hi⟩ := firstLength_rate_bound ha hw
  let C := A+D+D*(3+a.w/η)
  have hC : 0 < C := by unfold C; positivity
  let δ := min 1 (ε/2) / C
  have hδ : 0 < δ := by unfold δ; positivity
  have he : C * δ = min 1 (ε/2) := mul_div_cancel₀ _ hC.ne'
  filter_upwards [small_ball ha hw hD η K M N J ρ F T hδ] with R h S
  obtain ⟨hrad,_,hb⟩ := h S
  have ball {g : Forcing} (hg : ‖g‖ ≤ 1/R) : readBall a R D η K M N J ρ g :=
    (mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg _)).trans hrad
  have budget {g : Forcing} (hg : ‖g‖ ≤ 1/R) :
      ∀ᵐ t ∂half, endBudget a D (lengthAt R a.w t) (S.u g t) (S.ux g t) ≤ min 1 (ε/2) := by
    rw [← he]
    exact S.small_budget hA (hi R S.domain.long) (ball hg) (hb g hg).1 (hb g hg).2
  constructor
  · intro g hg
    filter_upwards [S.speed_by_budget (ball hg),budget hg] with t ht hk
    linarith [hk.trans (min_le_right _ _)]
  intro g j hg hj
  filter_upwards [S.speed_diff (ball hg) (ball hj)
    ((budget hj).mono fun _ hh => hh.trans (min_le_left _ _))] with t ht
  exact ht.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one)) (by positivity))

end LengthGrowth.RotatingFront.Rows.Join.ReadFamily

#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.speed_weight
#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.speed_ball
