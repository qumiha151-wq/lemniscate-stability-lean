import LengthGrowth.Scale.Observation

/-! Recovering nearly constant stress from energy and torque. -/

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

theorem op_bound {U : Op V} {v : V} {a b : ℝ} (hu : ‖U‖ ≤ a) (hv : ‖v‖ ≤ b) :
    ‖U v‖ ≤ a*b :=
  (U.le_opNorm v).trans (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu))

theorem dot_bound {u v : V} {a b : ℝ} (hu : ‖u‖ ≤ a) (hv : ‖v‖ ≤ b) :
    |⟪u,v⟫| ≤ a*b := by
  rw [← Real.norm_eq_abs]
  exact (norm_inner_le_norm ..).trans
    (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu))

theorem biv_bound {u v : V} {a b : ℝ} (hu : ‖u‖ ≤ a) (hv : ‖v‖ ≤ b) :
    ‖biv u v‖ ≤ 2*a*b := by
  apply (biv_norm ..).trans
  have := (norm_nonneg _).trans hu
  gcongr

theorem scalar_bound {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u : ℝ} {v : G} {a b : ℝ} (hu : |u| ≤ a) (hv : ‖v‖ ≤ b) :
    ‖u • v‖ ≤ a*b := by
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul hu hv (norm_nonneg _) ((abs_nonneg _).trans hu)

theorem sum_bound {G : Type*} [NormedAddCommGroup G]
    {u v : G} {a b : ℝ} (hu : ‖u‖ ≤ a) (hv : ‖v‖ ≤ b) : ‖u+v‖ ≤ a+b :=
  (norm_add_le ..).trans (add_le_add hu hv)

theorem dif_bound {G : Type*} [NormedAddCommGroup G]
    {u v : G} {a b : ℝ} (hu : ‖u‖ ≤ a) (hv : ‖v‖ ≤ b) : ‖u-v‖ ≤ a+b :=
  (norm_sub_le ..).trans (add_le_add hu hv)

theorem abs_mul_bd {u v a b : ℝ} (hu : |u| ≤ a) (hv : |v| ≤ b) : |u*v| ≤ a*b :=
  (abs_mul u v).le.trans (mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu))

theorem abs_add_bd {u v a b : ℝ} (hu : |u| ≤ a) (hv : |v| ≤ b) : |u+v| ≤ a+b :=
  (abs_add_le ..).trans (add_le_add hu hv)

theorem abs_sub_bd {u v a b : ℝ} (hu : |u| ≤ a) (hv : |v| ≤ b) : |u-v| ≤ a+b := by
  rw [← Real.norm_eq_abs] at hu hv ⊢
  exact dif_bound hu hv

namespace Data
variable (q s : Data V)

theorem ni : |q.n⁻¹| ≤ 4 := by rw [abs_of_pos (inv_pos.mpr q.n_pos)]; exact q.n_inv

theorem Z_bound {a c : ℝ} (b : ‖q.B‖ ≤ 1) (u : |q.A| ≤ a) (w : ‖q.C‖ ≤ c) :
    ‖q.Z‖ ≤ 4*(a+c) := by
  unfold Z
  simpa only [mul_one] using scalar_bound q.ni (sum_bound (scalar_bound u b) (op_bound w b))

theorem Z_dist (y : V) (h : 1/2 < ‖q.B‖) :
    q.Z-y = q.n⁻¹ • ((q.A-⟪y,q.B⟫) • q.B + (q.C-biv y q.B) q.B) := by
  have e := recover y q.B
  rw [← q.n_eq h] at e
  rw [Z,sub_apply,sub_smul,show q.A • q.B - ⟪y,q.B⟫ • q.B + (q.C q.B-biv y q.B q.B)
      = (q.A • q.B + q.C q.B) - (⟪y,q.B⟫ • q.B + biv y q.B q.B) by abel,
    e,smul_sub,inv_smul_smul₀ q.n_pos.ne']

theorem lin_eq (d : ⟪q.Z,q.B⟫ = q.A) :
    q.lin s = (s.A - ⟪q.Z,s.B⟫) • q.B + (s.C-biv q.Z s.B) q.B + q.defect s.B := by
  unfold lin defect
  rw [sub_apply,sub_apply,biv_apply,biv_apply,real_inner_comm q.B s.B,d]
  module

theorem rem_eq :
    q.rem s = q.n⁻¹ • (q.A • s.B + s.C q.B + q.C s.B - (2*⟪q.B,s.B⟫) • q.Z) := by
  unfold rem dz lin
  module

end Data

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

theorem a_res {w : ℝ → ℝ} (cw : Continuous w) (hw : BoundedWeight w)
    {x : ℝ} {z : V} {c : ℝ} (hW : ∀ u ∈ band, ‖p.W (x-u)-z‖ ≤ c) :
    |avg w p.e x - ⟪z,avg w p.T x⟫| ≤ 600*c := by
  rw [← avg_inner cw h.cT,← avg_sub cw h.ce (continuous_const.inner h.cT),
    ← Real.norm_eq_abs,show 600*c=2*(300*c*1) by ring]
  apply avg_sup
  intro u hu
  rw [Real.norm_eq_abs,← h.pure,← inner_sub_left]
  have a := dot_bound (hW u hu) (h.unit (x-u)).le
  simpa only [mul_one] using mul_le_mul (hw u hu) a (abs_nonneg _) (by norm_num)

theorem c_res {w : ℝ → ℝ} (cw : Continuous w) (hw : BoundedWeight w)
    {x : ℝ} {z : V} {c : ℝ} (hW : ∀ u ∈ band, ‖p.W (x-u)-z‖ ≤ c) :
    ‖avg w p.torque x - biv z (avg w p.T x)‖ ≤ 1200*c := by
  rw [← avg_biv cw h.cT,← avg_sub cw h.cτ (c_biv continuous_const h.cT),
    show 1200*c=2*(300*(2*c*1)) by ring]
  apply avg_sup
  intro u hu
  unfold Arc.torque
  have e : biv (p.W (x-u)) (p.T (x-u)) - biv z (p.T (x-u)) =
      biv (p.W (x-u)-z) (p.T (x-u)) := by rw [map_sub,sub_apply]
  rw [e]
  exact mul_le_mul (hw u hu) (biv_bound (hW u hu) (h.unit _).le)
    (norm_nonneg _) (by norm_num)

variable {x : ℝ} (a : (p.read x).A ≤ quiet)
include a

theorem recover_approx : ‖(p.read x).Z-p.W x‖ ≤ 7200*p.noise x := by
  have d : ∀ u ∈ band, ‖p.W (x-u)-p.W x‖ ≤ p.noise x := fun _ hu => h.W_osc x hu
  have e : |(p.read x).A-⟪p.W x,(p.read x).B⟫| ≤ 600*p.noise x := h.a_res cρ mild0.cap d
  have c : ‖(p.read x).C-biv (p.W x) (p.read x).B‖ ≤ 1200*p.noise x := by
    rw [h.angle_s]; exact h.c_res cρ mild0.cap d
  rw [(p.read x).Z_dist _ (h.Bfloor a)]
  apply (scalar_bound (p.read x).ni (sum_bound (scalar_bound e (h.Bcap x))
    (op_bound c (h.Bcap x)))).trans
  exact le_of_eq (by ring)

theorem near : ∀ u ∈ band, ‖p.W (x-u)-(p.read x).Z‖ ≤ 7201*p.noise x := by
  intro u hu
  have k := h.recover_approx a
  rw [norm_sub_rev] at k
  linarith only [norm_sub_le_norm_sub_add_norm_sub (p.W (x-u)) (p.W x) (p.read x).Z,
    h.W_osc x hu,k]

theorem defect : ‖(p.read x).defect‖ ≤ 8641200*p.noise x := by
  rw [Data.defect,h.angle_s]
  exact (h.c_res cρ mild0.cap (h.near a)).trans (le_of_eq (by ring))

theorem dz_noise : ‖(p.read x).dz (p.slope x)‖ ≤ 10000000000*p.noise x := by
  let q := p.read x
  let s := p.slope x
  have e : |s.A - ⟪q.Z,s.B⟫| ≤ 600*(7201*p.noise x) := h.a_res cρ₁ mild1.cap (h.near a)
  have c : ‖s.C - biv q.Z s.B‖ ≤ 1200*(7201*p.noise x) := by
    unfold s
    rw [h.angle_ss]; exact h.c_res cρ₁ mild1.cap (h.near a)
  have bs : ‖s.B‖ ≤ 256 := by
    unfold s
    rw [h.tan_slope]
    have n : √(p.read x).A ≤ 1 := sqrt_le_iff.mpr ⟨zero_le_one,a.trans (by norm_num [quiet])⟩
    linarith only [n,h.curvature_avg mild0 x]
  rw [Data.dz,q.lin_eq s (q.dot (h.Bfloor a) (h.antiC x))]
  apply (scalar_bound q.ni (sum_bound (sum_bound (scalar_bound e (h.Bcap x))
    (op_bound c (h.Bcap x))) (op_bound (h.defect a) bs))).trans
  linarith only [p.noise_nn x]
end Curve

end

end LengthGrowth.Scale
