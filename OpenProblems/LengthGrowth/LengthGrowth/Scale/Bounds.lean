import LengthGrowth.Scale.Budget

/-! Pointwise estimates in the transition region. -/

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

namespace Data
variable (q s t k : Data V)

variable {N : ℝ} (f : CutBound N) (z : ‖q.Z‖ ≤ 4096) (e : q.σ = ‖q.Z‖^2)
include f z e

theorem g_cap : |q.g| ≤ 10^8*N := by
  have a : |q.σ| ≤ 4096^2 := by
    rw [e,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) z 2
  apply (abs_mul_bd (f.s q.σ) a).trans
  linarith only [f.one]

theorem c_cap : |q.c| ≤ 10^9*N := by
  have a := χ01 q.σ
  rw [c]
  apply (abs_add_bd (le_refl |χ q.σ|) (q.g_cap f z e)).trans
  rw [abs_of_nonneg a.1]
  linarith only [f.one,a.2]

theorem dg_cap : |q.dg s| ≤ 10^12*N*‖q.dz s‖ := by
  have d : |⟪q.Z,q.dz s⟫| ≤ 4096*‖q.dz s‖ := dot_bound z le_rfl
  have a : |q.σ| ≤ 4096^2 := by
    rw [e,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) z 2
  have b : |(2:ℝ)| ≤ 2 := by norm_num
  apply (abs_add_bd (abs_mul_bd (abs_mul_bd (abs_mul_bd b (f.b q.σ)) d) a)
    (abs_mul_bd (f.s q.σ) (abs_mul_bd b d))).trans
  linarith only [mul_nonneg f.pos.le (norm_nonneg (q.dz s))]

theorem dc_cap : |q.dc s| ≤ 10^16*N*‖q.dz s‖ := by
  apply (abs_add_bd (abs_mul_bd (f.s q.σ) (dot_bound z (le_refl ‖q.dz s‖)))
    (q.dg_cap s f z e)).trans
  linarith only [mul_nonneg f.pos.le (norm_nonneg (q.dz s))]

theorem dH_cap : ‖q.dH s‖ ≤ 10^16*N*‖q.dz s‖ := by
  apply (sum_bound (scalar_bound (q.dg_cap s f z e) z)
    (scalar_bound (q.g_cap f z e) (le_refl ‖q.dz s‖))).trans
  linarith only [mul_nonneg f.pos.le (norm_nonneg (q.dz s))]

end Data

def overhead (N : ℝ) := 10^40*N
theorem CutBound.over {N : ℝ} (f : CutBound N) : 0 ≤ overhead N :=
  mul_nonneg (by norm_num) f.pos.le

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [CompleteSpace V]

namespace Curve
variable {p : Arc V} {L : ℝ} (h : Curve p L)
include h

variable {x : ℝ} (a : (p.read x).A ≤ quiet)
include a

theorem middle_value {N : ℝ} (f : CutBound N) (lo : tiny ≤ (p.read x).A) :
    -overhead N * vol p.e 1 x ≤ metricDensity p x := by
  have e := load_box h.ce p.en 1 x
  rw [← p.read_A,box_eq,one_pow,one_mul] at e
  have i := lo.trans e
  have b : 0 ≤ vol p.e 1 x := by linarith only [i,tiny_pos]
  have top : 11000000 + 1200*vol p.e 1 x ≤ 10^22 * vol p.e 1 x := by
    unfold tiny width quiet at i
    linarith only [i]
  let q := p.read x
  have v := dot_bound (op_bound (h.U_cap a) (h.Z_cap a)) ((h.dz_mass a).trans top)
  have d : |q.b*q.pair (p.slope x)| ≤ overhead N * vol p.e 1 x := by
    apply (abs_mul_bd (f.s q.σ) v).trans
    unfold overhead
    linarith only [mul_nonneg f.pos.le b]
  rw [metricDensity,q.I_eq _ (q.dot (h.Bfloor a) (h.antiC x))]
  have y := mul_nonneg (χ01 q.σ).1 (p.A_nn x)
  linarith only [(abs_le.mp d).1,y]

omit a in
theorem value_test {N : ℝ} (f : CutBound N) (x : ℝ) :
    Test quiet tiny (overhead N) p.e p.e 1 x (metricDensity p x) := by
  constructor
  · intro g
    rw [← p.read_A] at g
    rw [metricDensity,Data.on_I _ _ (h.tiny_load g),ave_one]
    exact le_refl _
  · intro g
    rw [← p.read_A] at g
    rw [metricDensity,Data.off_I _ _ ((half_lt_self quiet_pos).trans_le g)]
  · intro l u
    rw [← p.read_A] at l u
    exact h.middle_value u f l

end Curve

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

variable {x N : ℝ} (a : ((m.p t).read x).A ≤ quiet) (f : CutBound N)
include a f

theorem fluxP_bound :
    let p := m.p t
    let q := p.read x
    |q.dc (p.slope x)*p.P x| ≤ 10^33*N*p.noise x^2 := by
  let p := m.p t
  have g := h.active ht
  have v := (p.read x).dc_cap (p.slope x) f (g.Z_cap a) (g.ready x a).2
  apply (abs_mul_bd v ((h.gauge ht).P_cost a)).trans
  have d := mul_nonneg f.pos.le (p.noise_nn x)
  linarith only [mul_le_mul_of_nonneg_left (g.dz_linear a) d,
    mul_nonneg d (p.noise_nn x)]

theorem fluxQ_bound :
    let p := m.p t
    let q := p.read x
    |⟪q.dH (p.slope x),p.Q x⟫| ≤ 10^33*N*p.noise x^2 := by
  let p := m.p t
  have g := h.active ht
  have u := (p.read x).dH_cap (p.slope x) f (g.Z_cap a) (g.ready x a).2
  apply (dot_bound u ((h.gauge ht).Q_cost a)).trans
  have d := mul_nonneg f.pos.le (p.noise_nn x)
  linarith only [mul_le_mul_of_nonneg_left (g.dz_linear a) d,
    mul_nonneg d (p.noise_nn x)]

theorem cost_pay : |m.pay t x| ≤ overhead N*(m.p t).noise x^2 := by
  let p := m.p t
  let q := p.read x
  let s := p.slope x
  let r := m.mat t x
  have g := h.active ht
  have z : q.σ = ‖q.Z‖^2 := (g.ready x a).2
  have k := q.c_cap f (g.Z_cap a) z
  have u := h.alternating ht a (g.U_cap a) (g.antiU x)
  have v : ‖q.skew‖ ≤ 2*(512*4096)*4096 :=
    biv_bound (op_bound (g.U_cap a) (g.Z_cap a)) (g.Z_cap a)
  have j := h.alternating ht a v (biv_anti _ _)
  have d : |(2:ℝ)| ≤ 2 := by norm_num
  have m1 := abs_mul_bd k (g.loss_bound x)
  have m2 := abs_sub_bd (abs_add_bd m1 (h.fluxP_bound ht a f)) (h.fluxQ_bound ht a f)
  have m3 := abs_mul_bd (f.s q.σ) (abs_sub_bd
    (abs_sub_bd (h.defect_bound ht a) (h.angular_bound ht a)) (abs_mul_bd d u))
  have m4 := abs_mul_bd (abs_mul_bd d (f.b q.σ)) j
  rw [m.pay_eq]
  rw [q.exact_charge s r (g.antiU x) rfl (q.dot (g.Bfloor a) (g.antiC x)) z]
  apply (abs_sub_bd (abs_add_bd m2 m3) m4).trans
  unfold overhead
  linarith only [mul_nonneg f.pos.le (sq_nonneg (p.noise x))]

omit a in
theorem pay_test (x : ℝ) :
    Test quiet tiny (overhead N) (m.p t).e (m.p t).d 1 x (m.pay t x) := by
  constructor
  · intro g
    rw [← Arc.read_A] at g
    rw [m.pay_eq]
    rw [Data.on_charge _ _ _ ((h.active ht).tiny_load g),ave_one]
    exact le_refl _
  · intro g
    rw [← Arc.read_A] at g
    have l := (half_lt_self quiet_pos).trans_le g
    rw [Motion.pay,Motion.temporal,Motion.spatial,Data.off_df _ _ _ _ l,Data.off_di _ _ _ _ l,
      sub_zero]
  · intro _ g
    rw [← Arc.read_A] at g
    have l := (abs_le.mp (h.cost_pay ht g f)).1
    rwa [Arc.noise_sq,← neg_mul] at l

end Flow

end

end LengthGrowth.Scale
