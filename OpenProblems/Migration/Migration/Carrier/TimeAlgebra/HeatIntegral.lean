import Migration.Carrier.TimeAlgebra.IntegralProduct
import Migration.Carrier.HeatFourier.OddFields

/-! # A scale-independent frequency integral bound for each differentiated heat mode and for the odd slope -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TimeAlgebra

section
open TimeFourier
variable {k j ℓ : ℕ} {N ξ η x y : ℝ}
open HeatFourier SlowHeat
variable {J : ℕ} {α r : ℝ}

theorem intrinsic_scale (p : 0<r) (ξ : ℝ) :
    scale (2 * √r) ξ = scale 2 (ξ/r) := by
  unfold scale
  rw [mul_pow,sq_sqrt p.le,abs_div,abs_of_pos p]
  field_simp

theorem intrinsic (a : α∈Set.Icc (0:ℝ) (1/2)) (b : 1≤r) (u : j<J) (ξ : ℝ) :
    ‖multiplier J j α r ξ‖ ≤ (2 * fee J * r^j / r) * envelope 1 2 (ξ/r) := by
  have p : 0<r := by linarith
  have d := scaled a b (k:=1) (j:=j) (J:=J) u (2*√r) ξ
  have e : scale (2*√r) r ≤ 2 := by
    rw [intrinsic_scale p,div_self p.ne',scale]
    norm_num
  rw [pow_one,pow_one,intrinsic_scale p ξ] at d
  have h := fee_pos J
  have w := d.trans (mul_le_mul_of_nonneg_right e (by positivity))
  have v := scale_pos 2 (ξ/r)
  rw [envelope,pow_one,←mul_div_assoc,mul_one,le_div_iff₀ (by positivity),le_div_iff₀ p]
  rw [abs_div,abs_of_pos p]
  apply le_trans _ (w.trans_eq (show 2*(fee J * r^j) = 2*fee J*r^j by ring))
  exact le_of_eq (by field_simp)

theorem intrinsic_mass (a : α∈Set.Icc (0:ℝ) (1/2)) (b : 1≤r) (u : j<J) :
    (∫ ξ, ‖multiplier J j α r ξ‖) ≤ 16 * fee J * r^j := by
  have p : 0<r := by linarith
  have h := fee_pos J
  have c := (recover a b u).2.1
  have m := (integrable_comp_div_iff (envelope 1 2) p.ne').mpr
    (envelope_integrable le_rfl le_rfl)
  have z : (∫ ξ, envelope 1 2 ξ) ≤ 8 := by
    linarith [mass (N:=2) (k:=1) le_rfl le_rfl,log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
  apply (integral_mono c.norm (m.const_mul _) (intrinsic a b u)).trans
  rw [integral_const_mul,Measure.integral_comp_div,abs_of_pos p,smul_eq_mul,
    ←mul_assoc,div_mul_cancel₀ _ p.ne']
  exact (mul_le_mul_of_nonneg_left z (by positivity : 0≤2*fee J*r^j)).trans_eq (by ring)

end

/-! ## Logarithm-free mass bounds for the entire nonstationary slope jet -/

section
open TimeFourier
variable {k j ℓ : ℕ} {N ξ η x y : ℝ}
open HeatFourier SlowHeat
variable {J : ℕ} {α r : ℝ}
open HeatFourier.Odd Finset
variable {B : Band} {D e t q : ℝ}

theorem slope_mass (p : 0≤D) (a : α∈Set.Icc (0:ℝ) (1/2)) (u : j<J) (B : Band) :
    MassAtMost (16 * fee J * B.cap^j * D) (density B J j α D slope) := by
  intro q
  have c := fee_pos J
  have v := B.cap_pos
  let T (i : ℕ) (ξ : ℝ) := multiplier J j α (rate i) ξ *
    ↑(Odd.weight B D i * slope i q)
  have d (i : ℕ) (h : i∈active B) : Integrable (T i) :=
    ((recover a (rate_bounds B h).1 u).2.1).mul_const _
  have z (i : ℕ) (h : i∈active B) :
      (∫ ξ, ‖T i ξ‖) ≤ 16 * fee J * B.cap^j * (Odd.weight B D i * mode i) := by
    have b := rate_bounds B h
    have f := weight_nonneg B p i
    have l : |slope i q| ≤ mode i := by
      rw [Odd.slope,abs_mul,abs_of_pos (mode_pos _)]
      exact mul_le_of_le_one_right (mode_pos _).le (abs_cos_le_one _)
    simp only [T,norm_mul,Complex.norm_real,Real.norm_eq_abs,integral_mul_const,
      abs_of_nonneg f]
    have G : 16 * fee J * rate i ^ j ≤ 16 * fee J * B.cap^j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rate_nonneg i) b.2 _) (by positivity)
    exact mul_le_mul ((intrinsic_mass a b.1 u).trans G) (mul_le_mul_of_nonneg_left l f)
      (by positivity) (by positivity)
  change (∫ ξ, ‖∑ i∈active B, T i ξ‖) ≤ _
  have m (i : ℕ) (h : i∈active B) := (d i h).norm
  apply (integral_mono (integrable_finsetSum _ d).norm (integrable_finsetSum _ m)
    (fun ξ => norm_sum_le _ _)).trans
  rw [integral_finsetSum _ m]
  apply (sum_le_sum z).trans
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (total B D).le
  rw [←Odd.split B]
  exact le_add_of_nonneg_left (mul_nonneg (weight_nonneg B p 0) (mode_pos _).le)

end

end TimeAlgebra

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TimeAlgebra.intrinsic_mass
#print axioms MigrationGeometry.Carrier.TimeAlgebra.slope_mass
