import Migration.Carrier.Approximation

/-! # Bending density from the first two ordinary derivatives -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Repeat
variable {Z X : ℝ → ℂ} {x t r : ℝ} {n : ℕ}

def density (d : ℂ × ℂ) := (conj d.1 * d.2).im ^2 / ‖d.1‖^5
def data (X : ℝ → ℂ) (s : ℝ) := (deriv X s, deriv (deriv X) s)
def length (X : ℝ → ℂ) := ∫ s in (0:ℝ)..2*π, ‖deriv X s‖
def energy (X : ℝ → ℂ) := (∫ s in (0:ℝ)..2*π, density (data X s))/2

theorem density_cont {d : ℂ × ℂ} (v : d.1 ≠ 0) : ContinuousAt density d :=
  ((Complex.continuous_im.comp
    ((Complex.continuous_conj.comp continuous_fst).mul continuous_snd)).pow 2).continuousAt.div
    (continuous_fst.norm.pow 5).continuousAt (pow_ne_zero _ (norm_ne_zero_iff.mpr v))

theorem scaling (v a : ℂ) {b : ℝ} (p : 0 < b) (r : ℝ) :
    density ((b:ℂ)*v,((b*r:ℝ):ℂ)*a) = r^2 / b * density (v,a) := by
  simp only [density,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,
    map_mul,Complex.conj_ofReal]
  rw [mul_mul_mul_comm (b:ℂ) (conj v),← Complex.ofReal_mul,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  rw [mul_pow (n := 5)]
  simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow]
  ring_nf
  field_simp

def profile (Z : ℝ → ℂ) (x s : ℝ) : ℂ × ℂ :=
  (Z x*T s,Z x*((k s:ℂ)*N s))

theorem profile_period (Z : ℝ → ℂ) (x : ℝ) : Function.Periodic (profile Z x) (2*π) := by
  intro s
  simp only [profile,N,T_period s,k_period s]

theorem velocity_norm (Z : ℝ → ℂ) (x s : ℝ) : ‖(profile Z x s).1‖ = ‖Z x‖ := by
  simp [profile,T_norm]

theorem profile_energy (Z : ℝ → ℂ) (x s : ℝ) :
    density (profile Z x s) = k s^2 * ‖Z x‖⁻¹ := by
  have h : (profile Z x s).2 = ((k s : ℂ)*Complex.I)*(profile Z x s).1 := by
    simp only [profile,N]; ring
  rw [density,h,mul_comm (conj _),mul_assoc,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,velocity_norm]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,
    zero_mul,mul_zero,add_zero,mul_one,zero_add]
  by_cases e : ‖Z x‖ = 0
  · simp [e]
  field_simp

end Repeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Repeat.scaling
#print axioms MigrationGeometry.Carrier.Repeat.profile_energy
