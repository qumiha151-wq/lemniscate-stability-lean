import LengthGrowth.Threshold.Integral
import LengthGrowth.ActualFlow.SharpVirial
import LengthGrowth.ActualFlow.NormalizedProduct
import LengthGrowth.Turning.Evolution
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Bending, length and monotonicity on a pinched interval -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace LengthGrowth.Threshold

open LengthGrowth.ActualFlow
open Filter Topology
namespace Dynamics
variable (c : ForwardImmersion)

def U (t : ℝ) := 2*c.normalizedProduct t
def r (t : ℝ) := Real.sqrt (U c t) / c.length t
def K := LengthGrowth.Turning.Flow.turn c
def deficit (t : ℝ) := U c t - K c ^ 2
def Pinched (t : ℝ) := separated c.period (curvature (c.position t)) (r c t)

theorem jet {t : ℝ} (ht : 0 ≤ t) :
    Jet c.period (speed (c.position t)) (curvature (c.position t))
      (curvatureGradient (c.position t)) (force (c.position t)) := by
  have p := LengthGrowth.Turning.Flow.slice c ht
  exact ⟨p.period_pos,p.speed_pos,p.continuous_speed,p.continuous_force,
    p.curvature_deriv,p.gradient_deriv,p.curvature_end,p.gradient_end⟩

theorem U_id (t : ℝ) : U c t = 2*c.energy t*c.length t := by
  unfold U ForwardImmersion.normalizedProduct
  ring

theorem U_floor {t : ℝ} (ht : 0 ≤ t) : 4*Real.pi^2 ≤ U c t := by
  rw [U_id]
  linarith only [c.sharp_energy_length ht]

theorem U_pos {t : ℝ} (ht : 0 ≤ t) : 0 < U c t :=
  lt_of_lt_of_le (by positivity) (U_floor c ht)

theorem radius_pos {t : ℝ} (ht : 0 ≤ t) : 0 < r c t :=
  div_pos (Real.sqrt_pos.mpr (U_pos c ht)) (c.length_pos ht)

theorem radius_sq {t : ℝ} (ht : 0 ≤ t) : r c t ^ 2 * c.length t ^ 2 = U c t := by
  unfold r
  rw [←mul_pow,div_mul_cancel₀ _ (c.length_pos ht).ne',Real.sq_sqrt (U_pos c ht).le]

theorem rms {t : ℝ} (ht : 0 ≤ t) : r c t ^ 2 * c.length t = 2*c.energy t := by
  have h := radius_sq c ht
  rw [U_id] at h
  exact mul_right_cancel₀ (c.length_pos ht).ne' (by linarith only [h])

theorem deficit_nonneg (hf : c.IsNormalFEF) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ deficit c t := by
  have hp := c.length_pos ht
  have h := Turning.Flow.variance_nonneg c hf ht
  unfold Turning.Flow.variance Turning.Flow.mean at h
  field_simp at h
  unfold deficit K
  rw [U_id]
  linarith only [h]

theorem raw (hf : c.IsNormalFEF) {t : ℝ} (ht : 0 ≤ t) (hs : Pinched c t) :
    momentGap (r c t) (c.length t) |K c| (2*c.energy t) ≤
      momentLoss (r c t) (c.length t) (2*c.energy t) (c.dissipation t) (c.lengthRate t) := by
  have h := (jet c ht).estimate (radius_pos c ht) hs
  have e : bend c.period (speed (c.position t)) (curvature (c.position t)) = 2*c.energy t := by
    change _ = 2 * ((1/2)*bend _ _ _)
    rw [←mul_assoc,show (2:ℝ)*(1/2) = 1 by norm_num,one_mul]
    rfl
  have k : mass c.period (speed (c.position t)) (curvature (c.position t)) = K c :=
    c.nash_material_turn_conserved hf ht
  rw [e,k] at h
  exact h

end Dynamics

end LengthGrowth.Threshold

namespace LengthGrowth.Threshold

open LengthGrowth.ActualFlow
open Filter Topology
namespace Dynamics
variable (c : ForwardImmersion)

theorem U_continuous : ContinuousOn (U c) (Ici 0) :=
  continuousOn_const.mul c.normalizedProduct_continuousOn

theorem U_deriv (hf : c.IsNormalFEF) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (U c) (2*(c.energy t*c.lengthRate t-c.length t*c.dissipation t)) t :=
  (c.normalizedProduct_hasDerivAt_normal hf ht).const_mul 2

theorem decrease (hf : c.IsNormalFEF) {t : ℝ} (ht : 0 < t) (hs : Pinched c t) :
    deriv (U c) t ≤ -(gap/2) * (r c t)^4 * deficit c t := by
  have h := raw c hf ht.le hs
  have hp := c.length_pos ht.le
  have hr := rms c ht.le
  have hL : c.length t * momentLoss (r c t) (c.length t) (2*c.energy t)
      (c.dissipation t) (c.lengthRate t) = -2 * deriv (U c) t := by
    rw [(U_deriv c hf ht).deriv]
    unfold momentLoss
    linear_combination ((r c t)^4 * c.length t - 2*c.lengthRate t) * hr
  have hg : gap * (r c t)^4 * deficit c t ≤
      c.length t * momentGap (r c t) (c.length t) |K c| (2*c.energy t) := by
    have hx : 0 ≤ (r c t * c.length t - |K c|)^2 := sq_nonneg _
    rw [sub_sq,sq_abs] at hx
    have hbase : deficit c t ≤ c.length t * (2*c.energy t - 2*(r c t)*|K c| +
        (r c t)^2*c.length t) := by
      unfold deficit
      linarith only [hx,U_id c t]
    unfold momentGap
    have nn : 0 ≤ gap * (r c t)^4 := by unfold gap; positivity
    linarith only [mul_le_mul_of_nonneg_left hbase nn]
  have hh := hg.trans (mul_le_mul_of_nonneg_left h hp.le)
  rw [hL] at hh
  linarith only [hh]

theorem strict (hf : c.IsNormalFEF) {t : ℝ} (ht : 0 < t)
    (hs : Pinched c t) (h : K c ^ 2 < U c t) : deriv (U c) t < 0 := by
  apply lt_of_le_of_lt (decrease c hf ht hs)
  have hr := radius_pos c ht.le
  have hd : 0 < deficit c t := sub_pos.mpr h
  have hg : 0 < gap := by norm_num [gap]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by positivity)) hd

end Dynamics

end LengthGrowth.Threshold

namespace LengthGrowth.Threshold

open LengthGrowth.ActualFlow
open Filter Topology
namespace Dynamics
variable (c : ForwardImmersion)

def upper (t : ℝ) := (c.length t)^4 * (U c t)^4
def lower (t : ℝ) := (c.length t)^4 / (U c t)^4

theorem upper_continuous : ContinuousOn (upper c) (Ici 0) :=
  (c.length_continuousOn.pow 4).mul ((U_continuous c).pow 4)

theorem lower_continuous : ContinuousOn (lower c) (Ici 0) :=
  (c.length_continuousOn.pow 4).div ((U_continuous c).pow 4)
    (fun _ ht => (pow_pos (U_pos c ht) 4).ne')

theorem upper_pos {t : ℝ} (ht : 0 ≤ t) : 0 < upper c t :=
  mul_pos (pow_pos (c.length_pos ht) _) (pow_pos (U_pos c ht) _)

theorem upper_scale {t : ℝ} (ht : 0 ≤ t) :
    (r c t)^4 * upper c t = (U c t)^6 := by
  unfold upper
  have h := radius_sq c ht
  calc
    _ = ((r c t)^2*(c.length t)^2)^2 * (U c t)^4 := by ring
    _ = _ := by rw [h]; ring

theorem upper_rate (hf : c.IsNormalFEF) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (upper c) (deriv (upper c) t) t ∧
    deriv (upper c) t ≤ 2*(U c t)^6 := by
  have h := ((c.length_hasDerivAt_normal hf ht).pow 4).mul ((U_deriv c hf ht).pow 4)
  refine ⟨h.differentiableAt.hasDerivAt,?_⟩
  have e : deriv (upper c) t =
      8*(c.length t)^5*(U c t)^3 *
        (r c t ^ 2 * c.lengthRate t - c.dissipation t) := by
    have hr := rms c ht.le
    rw [←(show _ = deriv (upper c) t from h.deriv.symm)]
    norm_num [Pi.pow_apply]
    rw [U_id]
    linear_combination -(64*c.energy t^3*c.length t^7*c.lengthRate t)*hr
  have sq := LengthGrowth.Turning.Flow.slice c ht.le
  have nn : 0 ≤ Turning.dissipation c.period (speed (c.position t))
      (curvature (c.position t)) (force (c.position t)) (r c t^2/2) :=
    sq.nonneg (fun _ _ => sq_nonneg _)
  rw [sq.shifted_square] at nn
  have bend : Turning.mass c.period (speed (c.position t))
      (fun u => curvature (c.position t) u ^ 2) = 2*c.energy t := by
    change _ = 2 * ((1/2)*Turning.mass _ _ _)
    rw [←mul_assoc,show (2:ℝ)*(1/2) = 1 by norm_num,one_mul]
    rfl
  rw [bend] at nn
  change 0 ≤ c.dissipation t - 2*(r c t^2/2)*c.lengthRate t +
    (r c t^2/2)^2*(2*c.energy t) at nn
  have hp := c.length_pos ht.le
  have hu := U_pos c ht.le
  rw [e,←upper_scale c ht.le]
  unfold upper
  calc
    _ ≤ 8*c.length t^5*U c t^3*((r c t^2/2)^2*(2*c.energy t)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [nn]
    _ = _ := by rw [U_id]; ring

end Dynamics

end LengthGrowth.Threshold

namespace LengthGrowth.Threshold

open LengthGrowth.ActualFlow
open Filter Topology
namespace Dynamics
variable (c : ForwardImmersion)

/-- The derivative of (L/U)^4 is exactly 8 L^5 D/U^5. -/
theorem lower_deriv (hf : c.IsNormalFEF) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (lower c) (8*c.length t^5*c.dissipation t/U c t^5) t := by
  have h := ((c.length_hasDerivAt_normal hf ht).pow 4).div
    ((U_deriv c hf ht).pow 4) (show (U c^4) t ≠ 0 from (pow_pos (U_pos c ht.le) 4).ne')
  apply h.congr_deriv
  norm_num [Pi.pow_apply]
  have hu := U_pos c ht.le
  field_simp
  rw [U_id]
  ring

theorem lower_rate (hf : c.IsNormalFEF) {t : ℝ} (ht : 0 < t) :
    8*Real.pi^2 / U c t^3 ≤ deriv (lower c) t := by
  rw [(lower_deriv c hf ht).deriv]
  have hp := c.length_pos ht.le
  have hu := U_pos c ht.le
  field_simp
  rw [U_id]
  linarith only [mul_le_mul_of_nonneg_right (c.sharp_virial ht.le) (sq_nonneg (c.length t))]

theorem lower_turn (hf : c.IsNormalFEF) (hk : K c ≠ 0)
    {t : ℝ} (ht : 0 < t) : 2*(K c)^6 / U c t^5 ≤ deriv (lower c) t := by
  rw [(lower_deriv c hf ht).deriv]
  apply div_le_div_of_nonneg_right _ (pow_pos (U_pos c ht.le) _).le
  have h := Turning.Flow.compare c hf hk ht.le
  have hl := h.2.1.trans h.2.2
  change (K c)^6 / (4*c.length t ^ 5) ≤ c.dissipation t at hl
  have hp := c.length_pos ht.le
  rw [div_le_iff₀ (by positivity)] at hl
  linarith only [hl]

end Dynamics

end LengthGrowth.Threshold

namespace LengthGrowth.Threshold

open LengthGrowth.ActualFlow
open Filter Topology
namespace Dynamics
variable (c : ForwardImmersion)

def weighted (t : ℝ) := deficit c t * (upper c t)^(gap/4)

theorem weighted_continuous : ContinuousOn (weighted c) (Ici 0) :=
  ((U_continuous c).sub continuousOn_const).mul
    ((upper_continuous c).rpow_const (fun _ ht => Or.inl (upper_pos c ht).ne'))

theorem weighted_decrease (hf : c.IsNormalFEF) {t : ℝ} (ht : 0 < t)
    (hs : Pinched c t) :
    HasDerivAt (weighted c) (deriv (weighted c) t) t ∧ deriv (weighted c) t ≤ 0 := by
  have hu := upper_pos c ht.le
  have hd := deficit_nonneg c hf ht.le
  have h1 := decrease c hf ht hs
  obtain ⟨h2,h3⟩ := upper_rate c hf ht
  have h := (((U_deriv c hf ht).differentiableAt.hasDerivAt).sub_const (K c^2)).mul
    (h2.rpow_const (p := gap/4) (Or.inl hu.ne'))
  refine ⟨h.differentiableAt.hasDerivAt,?_⟩
  have he : deriv (weighted c) t =
      (deriv (U c) t * upper c t + deficit c t * deriv (upper c) t * (gap/4)) *
      (upper c t)^(gap/4) / upper c t := by
    rw [←(show _ = deriv (weighted c) t from h.deriv.symm),Real.rpow_sub_one hu.ne']
    unfold deficit
    field_simp
  rw [he]
  apply div_nonpos_of_nonpos_of_nonneg _ hu.le
  apply mul_nonpos_of_nonpos_of_nonneg _ (Real.rpow_nonneg hu.le _)
  have a := mul_le_mul_of_nonneg_right h1 hu.le
  rw [←upper_scale c ht.le] at h3
  have b := mul_le_mul_of_nonneg_left h3 (show 0 ≤ deficit c t*(gap/4) by
    unfold gap; positivity)
  linarith only [a,b]

theorem decay_on (hf : c.IsNormalFEF) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hp : ∀ x ∈ Ioo s t, Pinched c x) :
    U c t ≤ U c s ∧ weighted c t ≤ weighted c s := by
  rcases hst.eq_or_lt with hst|hst
  · rw [hst]; exact ⟨le_rfl,le_rfl⟩
  have sub : Icc s t ⊆ Ici 0 := fun _ hx => hs.trans hx.1
  have h (x : ℝ) (hx : x ∈ Ioo s t) := hs.trans_lt hx.1
  constructor
  · obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (U c) (deriv (U c))
      hst ((U_continuous c).mono sub)
      (fun x hx => (U_deriv c hf (h x hx)).differentiableAt.hasDerivAt)
    have hn := decrease c hf (h x hx) (hp x hx)
    have hn' : deriv (U c) x ≤ 0 := hn.trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num [gap]) (by positivity))
      (deficit_nonneg c hf (h x hx).le))
    rw [he,div_le_iff₀ (sub_pos.mpr hst),zero_mul,sub_nonpos] at hn'
    exact hn'
  · obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (weighted c) (deriv (weighted c))
      hst ((weighted_continuous c).mono sub)
      (fun x hx => (weighted_decrease c hf (h x hx) (hp x hx)).1)
    have hn := (weighted_decrease c hf (h x hx) (hp x hx)).2
    rw [he,div_le_iff₀ (sub_pos.mpr hst),zero_mul,sub_nonpos] at hn
    exact hn
end Dynamics

end LengthGrowth.Threshold

#print axioms LengthGrowth.Threshold.Dynamics.raw
#print axioms LengthGrowth.Threshold.Dynamics.deficit_nonneg
#print axioms LengthGrowth.Threshold.Dynamics.decrease
#print axioms LengthGrowth.Threshold.Dynamics.strict
#print axioms LengthGrowth.Threshold.Dynamics.upper_rate
#print axioms LengthGrowth.Threshold.Dynamics.lower_rate
#print axioms LengthGrowth.Threshold.Dynamics.lower_turn
#print axioms LengthGrowth.Threshold.Dynamics.weighted_decrease
#print axioms LengthGrowth.Threshold.Dynamics.decay_on
