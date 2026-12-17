import LengthGrowth.Scale.Velocity

/-! Energy and tangent in a moving window. -/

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
theorem cwork : Continuous p.work := h.cKs.inner h.cF

omit [CompleteSpace V] in
theorem speed_flux (x : ℝ) : HasDerivAt p.speed (2*p.work x - p.flux x) x := by
  apply (h.dSpeed x).congr_deriv
  have k : ⟪p.Ks x,p.F x⟫ = ⟪p.W x,p.F x⟫ := by
    rw [Arc.Ks,inner_sub_left,real_inner_smul_left,real_inner_comm (p.F x) (p.T x),
      h.perpendicular]
    ring
  rw [Arc.work,Arc.flux,k]
  ring

omit [CompleteSpace V] in
theorem flux_avg {w v : ℝ → ℝ} (kw : Kernel w v) (x : ℝ) :
    avg w p.flux x = 2*avg w p.work x - avg v p.speed x := by
  have u : Continuous (fun y => 2*p.work y) := h.cwork.const_mul _
  have j := kw.parts h.cSpeed (g:=fun y => 2*p.work y-p.flux y)
    (u.sub h.cφ) h.speed_flux x
  have k := avg_smul (2:ℝ) w p.work x
  simp only [smul_eq_mul] at k
  rw [avg_sub kw.c u h.cφ,k] at j
  linarith only [j]

variable {x : ℝ} (a : (p.read x).A ≤ quiet)
include a

theorem work_avg {w : ℝ → ℝ} (hw : Mild w) :
    |avg w p.work x| ≤ 19200*p.amp x*p.noise x := by
  rw [← Real.norm_eq_abs]
  apply (avg_cs (g:=fun u => √(ρ u)*‖p.Ks (x-u)‖) (c:=64)
    (cρ.sqrt.mul ((h.cKs.comp (continuous_const.sub continuous_id)).norm))
    (h.cforce x) _ (by norm_num)).trans
  · rw [← p.noise_eq]
    linarith only [mul_le_mul_of_nonneg_right (h.ks_weight a) (p.noise_nn x)]
  · intro u hu
    rw [Real.norm_eq_abs,Arc.work]
    exact (mul_le_mul (hw u hu) (abs_real_inner_le_norm ..) (abs_nonneg _)
      (by positivity)).trans (le_of_eq (by ring))

theorem flux_cost {w v : ℝ → ℝ} (kw : Kernel w v) (hw : Mild w) (hv : Mild v) :
    |avg w p.flux x| ≤ 40000*p.amp x*p.noise x := by
  rw [h.flux_avg kw]
  apply (abs_sub_bd (abs_mul_bd (le_refl |(2:ℝ)|) (h.work_avg a hw))
    (h.speed_avg a hv)).trans
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [mul_le_mul_of_nonneg_right (p.amp_one x) (p.noise_nn x),p.noise_nn x]

omit [CompleteSpace V] a in
theorem loss_bound (x : ℝ) : |p.loss x| ≤ 2*p.noise x^2 := by
  rw [Arc.loss,← Real.norm_eq_abs,p.noise_sq,vol_one]
  apply avg_abs (h.cd.comp (continuous_const.sub continuous_id))
  intro u hu
  rw [Real.norm_eq_abs,abs_of_nonneg (p.dn _),abs_of_nonneg (ρpos _)]
  exact mul_le_mul_of_nonneg_right (ρcap hu) (p.dn _)

end Curve

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [CompleteSpace V]

namespace Gauge
variable {p : Arc V} {L : ℝ} (g : Gauge p L)
include g

omit [CompleteSpace V] in
theorem E_decomp {w : ℝ → ℝ} (cw : Continuous w) (x : ℝ) :
    avg w (p.transportE (p.v x)) x = avg w p.flux x +
      avg w (fun y => (p.v y-p.v x)*p.e y) x :=
  avg_add cw g.cφ ((g.cv.sub continuous_const).mul g.ce) x

variable {x : ℝ} (a : (p.read x).A ≤ quiet)
include a

theorem P_cost : |p.P x| ≤ 41000*p.amp x*p.noise x := by
  let c := 128*p.amp x*p.noise x
  have c0 : 0 ≤ c := mul_nonneg (mul_nonneg (by norm_num) (p.amp_nn x)) (p.noise_nn x)
  have k : |avg ρ (fun y => (p.v y-p.v x)*p.e y) x| ≤ c := by
    rw [← Real.norm_eq_abs]
    apply le_trans _ (mul_le_of_le_one_right c0 ((le_abs_self _).trans (Curve.A_cap a)))
    change _ ≤ c * (∫ u in (-1:ℝ)..1, ρ u * p.e (x-u))
    apply avg_abs (cρ.mul (g.ce.comp (continuous_const.sub continuous_id)))
    intro u hu
    simp only [Real.norm_eq_abs,Pi.mul_apply,Function.comp_apply,abs_mul,
      abs_of_nonneg (p.en _),abs_of_nonneg (ρpos _)]
    rw [mul_left_comm c]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (g.dv a hu) (p.en _)) (ρpos u)
  rw [g.P_eq,g.E_decomp cρ]
  apply (abs_add_bd (g.flux_cost a kρ mild0 mild1) k).trans
  unfold c at *
  linarith only [c0]

theorem E_cost : |avg ρ₁ (p.transportE (p.v x)) x| ≤ 2200000*p.amp x^2*p.noise x := by
  let c := 128*p.amp x*p.noise x
  have c0 : 0 ≤ c := mul_nonneg (mul_nonneg (by norm_num) (p.amp_nn x)) (p.noise_nn x)
  have k : |avg ρ₁ (fun y => (p.v y-p.v x)*p.e y) x| ≤ c * (16384*p.amp x) := by
    rw [← Real.norm_eq_abs]
    apply (avg_l2 (g.cweighted x) (c:=4096*c*p.amp x) _ (mul_nonneg (by positivity) (p.amp_nn x))).trans
    · have d := (p.weight_L x).trans (by linarith only [Curve.root_small a] :
        2*√(p.read x).A ≤ 2)
      linarith only [mul_le_mul_of_nonneg_left d (mul_nonneg c0 (p.amp_nn x))]
    · intro u hu
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (p.en _)]
      have z := mul_le_mul_of_nonneg_right (g.dv a hu) (p.en (x-u))
      apply (mul_le_mul (mild1 u hu) z (by exact mul_nonneg (abs_nonneg _) (p.en _))
        (by positivity)).trans
      unfold Arc.e
      have b := mul_le_mul_of_nonneg_left (g.K_cap a hu)
        (mul_nonneg (mul_nonneg (sqrt_nonneg (ρ u)) c0) (norm_nonneg (p.K (x-u))))
      unfold c at *
      linarith only [b]
  rw [g.E_decomp cρ₁]
  apply (abs_add_bd (g.flux_cost a kρ₁ mild1 mild2) k).trans
  have b := mul_le_mul_of_nonneg_right (p.amp_one x) c0
  unfold c at *
  linarith only [b,c0]

end Gauge

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
namespace Flow
variable [CompleteSpace V] {m : Motion V} {S : ℝ} (h : Flow m S)
include h

variable {t : ℝ} (ht : t ∈ Ioo 0 S)
include ht

theorem P_s (x : ℝ) :
    HasDerivAt (m.p t).P₀ ((m.rate t x).A+(m.p t).loss x) x := by
  have c : Continuous (fun y => (m.p t).flux y+(m.p t).v y*(m.p t).e y) :=
    (h.active ht).cφ.add ((h.gauge ht).cv.mul (h.active ht).ce)
  have j := avg_direct cρ c (g:=fun y => m.en t y + (m.p t).d y)
    ((right h.cEn t).add (h.active ht).cd) (h.local_law ht) x
  rw [avg_add cρ (right h.cEn t) (h.active ht).cd] at j
  exact j

theorem Q_s (x : ℝ) :
    HasDerivAt (m.p t).Q₀ ((m.rate t x).B) x :=
  avg_direct cρ (right h.cXv t) (right h.ctT t) (h.Xv_s ht) x

theorem mat_A (x : ℝ) :
    (m.mat t x).A = avg ρ₁ ((m.p t).transportE ((m.p t).v x)) x - (m.p t).loss x := by
  have c : Continuous (fun y => (m.p t).flux y+(m.p t).v y*(m.p t).e y) :=
    (h.active ht).cφ.add ((h.gauge ht).cv.mul (h.active ht).ce)
  have j := (h.P_s ht x).unique (kρ.diff c x)
  rw [(h.gauge ht).weightedE cρ₁,← j]
  change (m.rate t x).A - (m.p t).v x * avg ρ₁ (m.p t).e x = _
  ring

theorem mat_B (x : ℝ) :
    (m.mat t x).B = avg ρ₁ ((m.p t).transportT ((m.p t).v x)) x := by
  rw [(h.gauge ht).weightedT cρ₁,← (h.Q_s ht x).unique (kρ.diff (right h.cXv t) x)]
  rfl

theorem At_cost {x : ℝ} (a : ((m.p t).read x).A ≤ quiet) :
    |(m.mat t x).A| ≤ 2300000*(m.p t).amp x^2*(m.p t).noise x := by
  rw [h.mat_A ht]
  apply (abs_sub_bd ((h.gauge ht).E_cost a) ((h.active ht).loss_bound x)).trans
  rw [Arc.amp_sq]
  linarith only [(m.p t).noise_nn x,sq_nonneg ((m.p t).noise x)]

theorem Bt_cost {x : ℝ} (a : ((m.p t).read x).A ≤ quiet) :
    ‖(m.mat t x).B‖ ≤ 80000*(m.p t).amp x*(m.p t).noise x := by
  rw [h.mat_B ht]
  exact (h.gauge ht).T_cost a cρ₁ mild1.cap

end Flow

end

end LengthGrowth.Scale
