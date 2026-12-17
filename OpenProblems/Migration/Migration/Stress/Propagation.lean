import Migration.Stress.Contact
import Migration.Stress.Time

/-! Weighted energy propagation and short-time avoidance. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Stress
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

/-- A time-dependent arclength profile and an observation window. -/
structure Track where
  p : ℝ → Jet
  L : ℝ → ℝ
  w : ℝ → Window

namespace Track

variable (x : Track)
def E (t : ℝ) := (x.p t).energy (x.L t)
def D (t : ℝ) := (x.p t).diss (x.L t)
def P (t : ℝ) := (x.w t).P (x.p t) (x.L t)
def Z (t : ℝ) := (x.w t).Z (x.p t) (x.L t)
def J (t : ℝ) := (x.w t).J (x.L t)
def Y (a t : ℝ) := x.P t + a^2*x.J t
def U (c t : ℝ) := x.E t + c*x.J t
def R (t : ℝ) := x.P t + (∫ b in (0:ℝ)..t, x.Z b)/4
def rate (t : ℝ) := ∫ s in (0:ℝ)..x.L t, (x.w t).rate (x.p t) s
def pace (t : ℝ) := ∫ s in (0:ℝ)..x.L t, (x.w t).pace (x.p t) s

end Track

/-- Exactly the balance laws used for localization. They will be derived
from the geometric velocity equation for a radial window. -/
structure Balance (x : Track) (S a : ℝ) : Prop where
  dur : 0 < S
  slice : ∀ t ∈ Icc 0 S, Valid (x.p t) (x.w t) (x.L t) a
  cE : ContinuousOn x.E (Icc 0 S)
  cP : ContinuousOn x.P (Icc 0 S)
  cJ : ContinuousOn x.J (Icc 0 S)
  cZ : Continuous x.Z
  dE : ∀ t ∈ Ioo 0 S, HasDerivAt x.E (-x.D t) t
  dP : ∀ t ∈ Ioo 0 S, HasDerivAt x.P (x.rate t) t
  dJ : ∀ t ∈ Ioo 0 S, HasDerivAt x.J (x.pace t) t

namespace Balance

variable {x : Track} {S a : ℝ} (h : Balance x S a)
include h

theorem first : Valid (x.p 0) (x.w 0) (x.L 0) a := h.slice 0 ⟨le_rfl,h.dur.le⟩
theorem last : Valid (x.p S) (x.w S) (x.L S) a := h.slice S ⟨h.dur.le,le_rfl⟩
theorem scale : 0 < a := h.first.scale
theorem energy_noninc : x.E S ≤ x.E 0 :=
  endpoint_le h.dur.le h.cE fun t ht =>
    ⟨_,neg_nonpos.mpr (h.slice t (Ioo_subset_Icc_self ht)).D,h.dE t ht⟩

theorem time_peak {y : ℝ → ℝ} (cy : Continuous y)
    (hy : ∀ t ∈ Ioo 0 S, ∃ s, y t ≤ (x.p t).k s ^ 2) :
    (∫ t in (0:ℝ)..S, y t)^3 ≤ 12*S^2*(x.E 0^2-x.E S^2) := by
  simpa only [sub_zero,Track.E] using integrated_peak (p:=x.p) (L:=x.L)
    h.dur.le (fun t ht => (h.slice t (Ioo_subset_Icc_self ht)).toLoop) h.cE h.dE cy hy

theorem dp_y {t : ℝ} (ht : t ∈ Icc 0 S) :
    x.rate t + a^2*x.pace t ≤ (22008*a^4+1500000*a^3*x.Y a t)*x.Y a t := by
  have z := h.slice t ht
  have e : x.rate t+x.Z t/4 ≤ 22000*a^4*x.P t+1500000*a^3*x.P t^2 := z.bending
  have j : a^2*x.pace t ≤ x.Z t/4+(a^2)^2*(4*x.P t+8*a^2*x.J t) := z.pace_bound _
  have np : 0 ≤ x.P t := z.P_nn
  have nj : 0 ≤ x.J t := z.J_nn
  have ap := h.scale
  have u : x.P t ≤ x.Y a t := le_add_of_nonneg_right (by exact mul_nonneg (sq_nonneg _) nj)
  have v := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ np u 2)
    (show 0 ≤ a^3 by positivity)
  unfold Track.Y at v ⊢
  linarith only [e,j,v,show 0 ≤ a^6*x.J t by positivity,show 0 ≤ a^4*x.P t by positivity]

theorem y_bound (sm : 2*(22008*a^4+1500000*a^3*x.Y a 0)*S ≤ 1) :
    x.Y a S ≤ 2*x.Y a 0 := by
  have ap := h.scale
  have cy : ContinuousOn (x.Y a) (Icc 0 S) := h.cP.add (continuousOn_const.mul h.cJ)
  exact double_initial (A:=22008*a^4) (B:=1500000*a^3) h.dur.le (by positivity)
    (by positivity) cy (fun t ht => (h.slice t ht).Y_nn)
    (fun t ht => ⟨_,(h.dP t ht).add ((h.dJ t ht).const_mul _),h.dp_y (Ioo_subset_Icc_self ht)⟩) sm

theorem no_contact (ts : 100000*S*a^4 ≤ 1) (small : 160*x.Y a 0 ≤ a) (s : ℝ) :
    (x.w S).u s < 1 := by
  have ap := h.scale
  have sp := h.dur
  have sm : 2*(22008*a^4+1500000*a^3*x.Y a 0)*S ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_left small (show 0 ≤ a^3*S by positivity),ts]
  apply lt_of_le_of_ne (h.last.unit s).2
  intro eq
  have det : a ≤ 72*x.Y a S := h.last.detects eq
  linarith only [det,h.y_bound sm,small,ap]

end Balance

end

section

open Real MeasureTheory
open scoped Interval

namespace Balance
variable {x : Track} {S a : ℝ} (h : Balance x S a)
include h

theorem restrict {b : ℝ} (hb : 0 < b) (hs : b ≤ S) : Balance x b a := by
  have sub : Icc (0:ℝ) b ⊆ Icc 0 S := Icc_subset_Icc_right hs
  have sub' : Ioo (0:ℝ) b ⊆ Ioo 0 S := Ioo_subset_Ioo le_rfl hs
  exact ⟨hb,fun t ht => h.slice t (sub ht),(h.cE.mono sub),(h.cP.mono sub),
    h.cJ.mono sub,h.cZ,fun t ht => h.dE t (sub' ht),
    fun t ht => h.dP t (sub' ht),fun t ht => h.dJ t (sub' ht)⟩

theorem P_le_R {t : ℝ} (ht : t ∈ Icc 0 S) : x.P t ≤ x.R t := by
  apply le_add_of_nonneg_right
  apply div_nonneg _ (by norm_num)
  apply intervalIntegral.integral_nonneg ht.1
  intro b hb
  exact (h.slice b ⟨hb.1,hb.2.trans ht.2⟩).Z_nn

theorem dR {t : ℝ} (ht : t ∈ Ioo 0 S) :
    HasDerivAt x.R (x.rate t+x.Z t/4) t :=
  (h.dP t ht).add ((intervalIntegral.integral_hasDerivAt_right (h.cZ.intervalIntegrable ..)
      (h.cZ.stronglyMeasurableAtFilter _ _) h.cZ.continuousAt).div_const _)

theorem dp_r {t : ℝ} (ht : t ∈ Icc 0 S) :
    x.rate t+x.Z t/4 ≤ (22000*a^4+1500000*a^3*x.R t)*x.R t := by
  have z := h.slice t ht
  have e : x.rate t+x.Z t/4 ≤ 22000*a^4*x.P t + 1500000*a^3*x.P t^2 := z.bending
  have n : 0 ≤ x.P t := z.P_nn
  have ap := h.scale
  have w := h.P_le_R ht
  linarith only [e,mul_le_mul_of_nonneg_left w (show 0 ≤ a^4 by positivity),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ n w 2) (show 0 ≤ a^3 by positivity)]

/-- Propagation of weighted energy and dissipation on a full time window. -/
theorem localization (sm : 2*(22000*a^4+1500000*a^3*x.P 0)*S ≤ 1) :
    x.P S+(∫ t in (0:ℝ)..S, x.Z t)/4 ≤ 2*x.P 0 := by
  have q : x.R 0 = x.P 0 := by simp [Track.R]
  have ap := h.scale
  have cr : ContinuousOn x.R (Icc 0 S) := by
    have c : Continuous (fun t => ∫ v in (0:ℝ)..t, x.Z v) :=
      continuous_iff_continuousAt.mpr (fun _ =>
        (intervalIntegral.integral_hasDerivAt_right (h.cZ.intervalIntegrable ..)
          (h.cZ.stronglyMeasurableAtFilter _ _) h.cZ.continuousAt).continuousAt)
    exact h.cP.add ((c.div_const 4).continuousOn)
  rw [← q] at sm ⊢
  exact double_initial (A:=22000*a^4) (B:=1500000*a^3) h.dur.le (by positivity)
    (by positivity) cr
    (fun t ht => le_trans (h.slice t ht).P_nn (h.P_le_R ht))
    (fun t ht => ⟨_,h.dR ht,h.dp_r (Ioo_subset_Icc_self ht)⟩) sm

end Balance

end

end MigrationGeometry.Stress
