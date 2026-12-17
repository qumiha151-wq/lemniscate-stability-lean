import LengthGrowth.Scale.Moment

/-! Size of the recovered derivatives and cancellation of the two energy components. -/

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
variable (q s : Data V)

theorem rem_cap {b c : ℝ} (hc : ‖q.C‖ ≤ 512) (hb : ‖q.B‖ ≤ 1) (ha : |q.A| ≤ 1)
    (hz : ‖q.Z‖ ≤ 4096) (bs : ‖s.B‖ ≤ b) (cs : ‖s.C‖ ≤ c) :
    ‖q.rem s‖ ≤ 40000*b+4*c := by
  rw [q.rem_eq]
  apply (scalar_bound q.ni (dif_bound (sum_bound (sum_bound (scalar_bound ha bs)
    (op_bound cs hb)) (op_bound hc bs))
    (scalar_bound (abs_mul_bd (le_refl |(2:ℝ)|) (dot_bound hb bs)) hz))).trans
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [(norm_nonneg _).trans bs]

theorem project {a : ℝ} (hb : ‖q.B‖ ≤ 1) (sa : |s.A| ≤ a) :
    ‖(q.n⁻¹*s.A) • q.B‖ ≤ 4*a := by
  simpa only [mul_one] using scalar_bound (abs_mul_bd q.ni sa) hb

theorem split (s : Data V) : q.dz s = q.rem s + (q.n⁻¹*s.A) • q.B := by
  rw [rem,sub_add_cancel]

end Data

variable [CompleteSpace V]
namespace Curve
variable {p : Arc V} {L x : ℝ} (h : Curve p L) (a : (p.read x).A ≤ quiet)
include h a

theorem rem_s : ‖(p.read x).rem (p.slope x)‖ ≤ 11000000 :=
  ((p.read x).rem_cap (p.slope x) (h.C_cap a) (h.Bcap x) (A_cap a) (h.Z_cap a)
    (h.Bs_cap a) (h.Cs_cap a)).trans (by norm_num)

theorem dz_cap : ‖(p.read x).dz (p.slope x)‖ ≤ 12000000*p.amp x := by
  rw [Data.split]
  apply (sum_bound (h.rem_s a) ((p.read x).project (p.slope x) (h.Bcap x)
    (h.As_cap a mild1))).trans
  linarith only [p.amp_one x]

theorem dz_mass :
    ‖(p.read x).dz (p.slope x)‖ ≤ 11000000+1200*vol p.e 1 x := by
  have i : |(p.slope x).A| ≤ 300*vol p.e 1 x := by
    rw [← Real.norm_eq_abs,vol_one]
    apply avg_abs (h.ce.comp (continuous_const.sub continuous_id))
    intro u hu
    rw [Real.norm_eq_abs,abs_of_nonneg (p.en _)]
    exact mul_le_mul_of_nonneg_right (mild1.cap u hu) (p.en _)
  rw [Data.split]
  apply (sum_bound (h.rem_s a) ((p.read x).project (p.slope x) (h.Bcap x) i)).trans
  exact le_of_eq (by ring)

theorem dz_linear :
    ‖(p.read x).dz (p.slope x)‖ * p.amp x ≤ 20000000000*p.noise x := by
  rcases le_total (p.noise x) 1 with z|z
  · have j : p.amp x ≤ 2 := by nlinarith only [p.amp_sq x,z]
    apply (mul_le_mul (h.dz_noise a) j (p.amp_nn x) (mul_nonneg (by norm_num)
      (p.noise_nn x))).trans
    exact le_of_eq (by ring)
  apply (mul_le_mul_of_nonneg_right (h.dz_cap a) (p.amp_nn x)).trans
  linarith only [p.amp_sq x,z]

theorem defect_linear :
    ‖(p.read x).defect‖ * p.amp x^2 ≤ 20000000*p.noise x := by
  rw [p.amp_sq,mul_add,mul_one]
  linarith only [h.defect a,mul_le_mul_of_nonneg_right (h.defect_cap a) (p.noise_nn x),
    p.noise_nn x]

end Curve

namespace Flow
variable {m : Motion V} {S t x : ℝ} (h : Flow m S)
    (ht : t ∈ Ioo 0 S) (a : ((m.p t).read x).A ≤ quiet)
include h ht a

theorem rem_t : ‖((m.p t).read x).rem (m.mat t x)‖ ≤
    4000000000*(m.p t).amp x*(m.p t).noise x := by
  have g := h.active ht
  apply (((m.p t).read x).rem_cap _ (g.C_cap a) (g.Bcap x) (Curve.A_cap a) (g.Z_cap a)
    (h.Bt_cost ht a) (h.Ct_cost ht a)).trans
  linarith only [mul_nonneg ((m.p t).amp_nn x) ((m.p t).noise_nn x)]

theorem dz_t : ‖((m.p t).read x).dz (m.mat t x)‖ ≤
    5000000000*(m.p t).amp x^2*(m.p t).noise x := by
  let p := m.p t
  rw [Data.split]
  apply (sum_bound (h.rem_t ht a) ((p.read x).project _ ((h.active ht).Bcap x)
    (h.At_cost ht a))).trans
  have d := mul_nonneg (p.amp_nn x) (p.noise_nn x)
  linarith only [d,mul_le_mul_of_nonneg_right (p.amp_one x) d]

end Flow

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Data
variable (q s t : Data V)

/-- The potentially large energy components in both derivatives are
parallel. Every alternating two-form discards their product. -/
theorem alternating {J : Op V} :
    ⟪J (q.dz t),q.dz s⟫ = ⟪J (q.rem t),q.dz s⟫ +
      (q.n⁻¹*t.A)*⟪J q.B,q.dz s⟫ := by
  conv_lhs => rw [q.split t]
  rw [map_add,map_smul,inner_add_left,real_inner_smul_left]

theorem missing {J : Op V} (h : Anti J) :
    ⟪J q.B,q.dz s⟫ = ⟪J q.B,q.rem s⟫ := by
  rw [q.split s,inner_add_right,real_inner_smul_right,h.null,mul_zero,add_zero]

end Data

variable [CompleteSpace V]
namespace Curve
variable {p : Arc V} {L x : ℝ} (g : Curve p L) (a : (p.read x).A ≤ quiet)
include g a

theorem project_bound {J : Op V} {c : ℝ} (b : ‖J‖ ≤ c) (anti : Anti J) :
    |⟪J (p.read x).B,(p.read x).dz (p.slope x)⟫| * p.amp x^2 ≤
      c * 11000000000*p.noise x := by
  have j : ‖J (p.read x).B‖ ≤ c := by simpa only [mul_one] using op_bound b (g.Bcap x)
  have l := dot_bound j (g.rem_s a)
  rw [← (p.read x).missing (p.slope x) anti] at l
  rw [p.amp_sq,mul_add,mul_one]
  linarith only [dot_bound j (g.dz_noise a),mul_le_mul_of_nonneg_right l (p.noise_nn x),
    mul_nonneg ((norm_nonneg _).trans b) (p.noise_nn x)]

end Curve

namespace Flow
variable {m : Motion V} {S t x : ℝ} (h : Flow m S)
    (ht : t ∈ Ioo 0 S) (a : ((m.p t).read x).A ≤ quiet)
include h ht a

theorem alternating {J : Op V} {c : ℝ} (b : ‖J‖ ≤ c) (anti : Anti J) :
    let p := m.p t
    let q := p.read x
    |⟪J (q.dz (m.mat t x)),q.dz (p.slope x)⟫| ≤ c * 10^21 * p.noise x^2 := by
  let p := m.p t
  let q := p.read x
  let s := p.slope x
  let r := m.mat t x
  have g := h.active ht
  have n := p.noise_nn x
  have u := (norm_nonneg _).trans b
  have d := mul_nonneg u n
  dsimp only
  rw [q.alternating s r (J:=J)]
  apply (abs_add_bd (dot_bound (op_bound b (h.rem_t ht a)) (le_refl ‖q.dz s‖))
    (abs_mul_bd (abs_mul_bd q.ni (h.At_cost ht a)) (le_refl |⟪J q.B,q.dz s⟫|))).trans
  linarith only [mul_le_mul_of_nonneg_left (g.dz_linear a) d,
    mul_le_mul_of_nonneg_right (g.project_bound a b anti) n,mul_nonneg d n]

theorem defect_bound :
    let p := m.p t
    let q := p.read x
    |⟪q.defect q.Z,q.dz (m.mat t x)⟫| ≤ 10^21 * p.noise x^2 := by
  let p := m.p t
  have g := h.active ht
  apply (dot_bound (op_bound (le_refl ‖(p.read x).defect‖) (g.Z_cap a))
    (h.dz_t ht a)).trans
  linarith only [mul_le_mul_of_nonneg_right (g.defect_linear a) (p.noise_nn x),
    sq_nonneg (p.noise x)]

theorem angular_bound :
    let p := m.p t
    let q := p.read x
    |⟪(m.mat t x).U q.Z,q.dz (p.slope x)⟫| ≤ 10^21 * p.noise x^2 := by
  let p := m.p t
  have g := h.active ht
  apply (dot_bound (op_bound (h.Ut_cost ht a) (g.Z_cap a))
    (le_refl ‖(p.read x).dz (p.slope x)‖)).trans
  linarith only [mul_le_mul_of_nonneg_right (g.dz_linear a) (p.noise_nn x),
    sq_nonneg (p.noise x)]

end Flow

end

end LengthGrowth.Scale
