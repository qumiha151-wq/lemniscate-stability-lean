import LengthGrowth.Scale.Power

/-! Divergence of the diameter, vanishing of energy and sub-square-root growth. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Scale
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [CompleteSpace V]

namespace Curve
variable {p : Arc V} {L : ℝ} (h : Curve p L)
include h

omit [CompleteSpace V] in
/-- Center-free lower bound for the second moment about any point. -/
theorem variance (z : V) :
    L^2 ≤ 2*p.energy L*(∫ s in (0:ℝ)..L, ‖p.X s-z‖^2) := by
  have j (x : ℝ) : HasDerivAt (fun s => ⟪p.T s,p.X s-z⟫)
      (1+⟪p.K x,p.X x-z⟫) x := by
    apply ((h.Ts x).inner ℝ ((h.Xs x).sub_const z)).congr_deriv
    rw [real_inner_self_eq_norm_sq,h.unit,one_pow]
  have c := h.cX.sub (continuous_const (y:=z))
  have b : Continuous (fun s => ⟪p.K s,p.X s-z⟫) := h.cK.inner c
  have v := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=L)
    (fun x _ => j x) ((b.const_add _).intervalIntegrable ..)
  have pe := h.pT 0
  have pq := h.close 0
  rw [zero_add] at pe pq
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable ..)
    (b.intervalIntegrable ..),pe,pq,sub_self,intervalIntegral.integral_const,
    smul_eq_mul,sub_zero,mul_one] at v
  have k : L ≤ ∫ s in (0:ℝ)..L, ‖p.K s‖*‖p.X s-z‖ := by
    have i : (∫ s in (0:ℝ)..L, -⟪p.K s,p.X s-z⟫) ≤
        ∫ s in (0:ℝ)..L, ‖p.K s‖*‖p.X s-z‖ :=
      intervalIntegral.integral_mono_on h.pos.le (b.neg.intervalIntegrable ..)
        ((h.cK.norm.mul c.norm).intervalIntegrable ..)
        (fun _ _ => (neg_le_abs _).trans (abs_real_inner_le_norm ..))
    rw [intervalIntegral.integral_neg] at i
    linarith only [i,v]
  have r := (pow_le_pow_left₀ h.pos.le k 2).trans
    (int_mul_sq_le h.cK.norm (g:=fun s => ‖p.X s-z‖) c.norm h.pos.le)
  unfold Arc.energy Arc.e
  rw [intervalIntegral.integral_div]
  linarith only [r]

theorem reach (z : V) :
    ∃ x ∈ Icc 0 L, L ≤ 2*p.energy L*‖p.X x-z‖^2 ∧ 1 ≤ 2*p.energy L*‖p.X x-z‖ := by
  have c : Continuous (fun x => ‖p.X x-z‖^2) := (h.cX.sub continuous_const).norm.pow 2
  obtain ⟨x,hx,top⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.pos.le) c.continuousOn
  have e := h.energy_pos
  have b : (∫ s in (0:ℝ)..L, ‖p.X s-z‖^2) ≤ ∫ _ in (0:ℝ)..L, ‖p.X x-z‖^2 :=
    intervalIntegral.integral_mono_on h.pos.le (c.intervalIntegrable ..)
      (continuous_const.intervalIntegrable ..) (fun _ hs => top hs)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at b
  have l : L ≤ 2*p.energy L*‖p.X x-z‖^2 := by
    apply le_of_mul_le_mul_left _ h.pos
    linarith only [h.variance z,mul_le_mul_of_nonneg_left b e.le]
  refine ⟨x,hx,l,le_of_sq_le_sq ?_ (by positivity)⟩
  linarith only [h.bending,mul_le_mul_of_nonneg_left l e.le]

end Curve

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [CompleteSpace V]

/-- A single arclength lift on the positive time half-line. -/
def Global (m : Motion V) : Prop := ∀ S : ℝ, 0 < S → Flow m S

namespace Global
variable {m : Motion V} (h : Global m)
include h

omit [CompleteSpace V] in
theorem curve {t : ℝ} (ht : 0 < t) : Curve (m.p t) (m.L t) :=
  (h t ht).slice t ⟨ht.le,le_rfl⟩

theorem vanish : Tendsto m.E atTop (𝓝 0) := by
  let y := universal
  have a := tendsto_rpow_neg_atTop (div_pos y.hp y.beta2)
  have b := a.const_mul (y.C*((m.L 0)^y.β*m.E 0)^((3:ℝ)/(3-y.β)))
  rw [mul_zero] at b
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b
  · exact (eventually_gt_atTop (0:ℝ)).mono fun _ ht => (h.curve ht).energy_pos.le
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [← neg_div]
    exact (h t ht).energy_bound y

theorem sub_half : Tendsto (fun t => m.L t / √t) atTop (𝓝 0) := by
  let y := universal
  let B := y.C*((m.L 0)^y.β*m.E 0)
  have a := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).const_mul (2*m.L 0)
  have b := (tendsto_rpow_neg_atTop (div_pos y.hp (by norm_num : (0:ℝ) < 4))).const_mul B
  have k := a.add b
  rw [mul_zero,mul_zero,zero_add] at k
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds k
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact div_nonneg (h.curve ht).pos.le (sqrt_nonneg _)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have j : m.L t ≤ 2*m.L 0+B*t^(((2:ℝ)-y.β)/4) :=
    (h t ht).length_bound y t ⟨ht.le,le_rfl⟩
  apply (div_le_div_of_nonneg_right j (sqrt_nonneg t)).trans
  rw [Real.sqrt_eq_rpow,add_div,mul_div_assoc B,← Real.rpow_sub ht,
    show ((2:ℝ)-y.β)/4-1/2 = -(y.β/4) by ring,Real.rpow_neg ht.le (1/2),div_eq_mul_inv]

theorem spreading : Tendsto m.L atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro L
  have d := h.vanish.const_mul (2*L)
  rw [mul_zero] at d
  filter_upwards [eventually_gt_atTop (0:ℝ), d.eventually_lt_const zero_lt_one] with t ht v
  have k := h.curve ht
  apply le_of_mul_le_mul_right _ (show 0 < m.E t from k.energy_pos)
  change 2*L*m.E t < 1 at v
  have j : 1 ≤ 2*m.L t*m.E t := k.bending
  linarith only [v,j]

theorem outside_every_ball (R : ℝ) :
    ∀ᶠ t in atTop, ∀ z : V, ∃ x ∈ Icc 0 (m.L t), R < ‖(m.p t).X x-z‖ := by
  have d := h.vanish.const_mul (2*R)
  rw [mul_zero] at d
  filter_upwards [eventually_gt_atTop (0:ℝ), d.eventually_lt_const zero_lt_one] with t ht v z
  have k := h.curve ht
  obtain ⟨x,hx,_,u⟩ := k.reach z
  refine ⟨x,hx,?_⟩
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ m.E t from k.energy_pos.le)
  change 2*R*m.E t < 1 at v
  change 1 ≤ 2*m.E t*‖(m.p t).X x-z‖ at u
  linarith only [v,u]

end Global

end

end LengthGrowth.Scale
