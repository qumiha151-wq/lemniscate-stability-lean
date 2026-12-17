import Migration.Density.Lap
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Two bounded primitives and the single logarithmic loss. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Density
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

namespace Peaks
open Real

def cost (d : ℝ) := 1+log (3/d)
def ell (d x : ℝ) := log ((√(d^2+sin x^2)+sin x)/d)
def L (d x : ℝ) := cos x*ell d x
def B (d x : ℝ) := cos x*arctan (sin x/d)
def Ld (d x : ℝ) := -sin x*ell d x+cos x^2/√(d^2+sin x^2)
def Bd (d x : ℝ) := -sin x*arctan (sin x/d)+cos x^2*d/(d^2+sin x^2)

variable {d : ℝ}

theorem cost_ge (pd : 0<d) (sd : d≤1/2) : 1≤cost d := by
  unfold cost
  exact le_add_of_nonneg_right (log_nonneg ((le_div_iff₀ pd).mpr (by linarith)))

theorem rad (pd : 0<d) (x : ℝ) : 0 < √(d^2+sin x^2)+sin x := by
  have h := sq_sqrt (show 0≤d^2+sin x^2 by positivity)
  nlinarith [sqrt_nonneg (d^2+sin x^2),sq_pos_of_pos pd]

theorem ell_bound (pd : 0<d) (sd : d≤1/2) (x : ℝ) :
    |ell d x| ≤ log (3/d) := by
  have h := sq_sqrt (show 0≤d^2+sin x^2 by positivity)
  have a : √(d^2+sin x^2) ≤ 2 := by
    nlinarith [Real.sin_sq_le_one x]
  have p := rad pd x
  unfold ell
  rw [abs_le]
  constructor
  · rw [←log_inv,inv_div]
    apply log_le_log (by positivity)
    rw [div_le_div_iff₀ (by positivity) pd]
    nlinarith [mul_le_mul_of_nonneg_right
      (show √(d^2+sin x^2)-sin x≤3 by linarith [neg_one_le_sin x]) p.le]
  · apply log_le_log (by positivity)
    exact div_le_div_of_nonneg_right (by linarith [sin_le_one x]) pd.le

theorem arctan_bound (d x : ℝ) : |arctan (sin x/d)| ≤ 2 := by
  rw [abs_le]
  constructor <;> linarith [neg_pi_div_two_lt_arctan (sin x/d),arctan_lt_pi_div_two (sin x/d),
    pi_lt_four]

theorem del (pd : 0<d) (x : ℝ) :
    HasDerivAt (ell d) (cos x/√(d^2+sin x^2)) x := by
  have p : 0<d^2+sin x^2 := by positivity
  have a := rad pd x
  have u := (((hasDerivAt_sin x).pow 2).const_add (d^2)).sqrt p.ne'
  have v := ((u.add (hasDerivAt_sin x)).div_const d).log (div_pos a pd).ne'
  convert v using 1 <;> try rfl
  have h := sqrt_pos_of_pos p
  simp only [Pi.add_apply,Pi.pow_apply]
  field_simp
  ring

theorem dL (pd : 0<d) (x : ℝ) : HasDerivAt (L d) (Ld d x) x := by
  convert (hasDerivAt_cos x).mul (del pd x) using 1 <;> try rfl
  unfold Ld
  ring

theorem dB (pd : 0<d) (x : ℝ) : HasDerivAt (B d) (Bd d x) x := by
  convert (hasDerivAt_cos x).mul ((hasDerivAt_sin x).div_const d).arctan using 1 <;> try rfl
  unfold Bd
  have p : 0<d^2+sin x^2 := by positivity
  rw [show 1+(sin x/d)^2=(d^2+sin x^2)/d^2 by field_simp]
  field_simp

end Peaks

end

section

namespace Peaks
open Real
variable {d : ℝ}

theorem size_L (pd : 0<d) (sd : d≤1/2) (x : ℝ) : |L d x|≤cost d := by
  unfold L cost
  rw [abs_mul]
  linarith [mul_le_of_le_one_left (abs_nonneg (ell d x)) (abs_cos_le_one x),
    ell_bound pd sd x]

theorem size_B (d x : ℝ) : |B d x|≤2 := by
  unfold B
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one x)).trans (arctan_bound d x)

theorem pay_L (pd : 0<d) (sd : d≤1/2) (x : ℝ) :
    1/(|sin x|+d) ≤ cost d + Ld d x := by
  have l : √(d^2+sin x^2) ≤ |sin x|+d := by
    apply (sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    nlinarith [sq_abs (sin x),mul_nonneg (abs_nonneg (sin x)) pd.le]
  have a : sin x^2/(|sin x|+d)≤1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_abs (sin x),abs_sin_le_one x,abs_nonneg (sin x)]
  have b := div_le_div_of_nonneg_left (sq_nonneg (cos x)) (by positivity) l
  have s : sin x^2/(|sin x|+d)+cos x^2/(|sin x|+d) = 1/(|sin x|+d) := by
    rw [←add_div,sin_sq_add_cos_sq]
  have eq := le_abs_self (sin x*ell d x)
  rw [abs_mul] at eq
  unfold cost Ld
  linarith [mul_le_of_le_one_left (abs_nonneg (ell d x)) (abs_sin_le_one x),ell_bound pd sd x]

theorem pay_B (pd : 0<d) (sd : d≤1/2) (x : ℝ) :
    d/(|sin x|+d)^2 ≤ 3 + Bd d x := by
  have l : d^2+sin x^2 ≤ (|sin x|+d)^2 := by
    nlinarith [sq_abs (sin x),mul_nonneg (abs_nonneg (sin x)) pd.le]
  have a : sin x^2*d/(|sin x|+d)^2≤1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left sd (sq_nonneg (sin x)),sq_nonneg d]
  have b := div_le_div_of_nonneg_left (show 0≤cos x^2*d by positivity) (by positivity) l
  have s : sin x^2*d/(|sin x|+d)^2+cos x^2*d/(|sin x|+d)^2=d/(|sin x|+d)^2 := by
    rw [←add_div,←add_mul,sin_sq_add_cos_sq,one_mul]
  have eq := le_abs_self (sin x*arctan (sin x/d))
  rw [abs_mul] at eq
  unfold Bd
  linarith [mul_le_of_le_one_left (abs_nonneg (arctan (sin x/d))) (abs_sin_le_one x),
    arctan_bound d x]

end Peaks

end

section

namespace Peaks
open Real
variable {d μ N H : ℝ} {Y Z F : ℝ → ℂ} {z : ℂ}

/-- Two types of peaks. Only the simple pole incurs a logarithm. -/
theorem estimate (hz : z.re=1/2) (mu : μ^2=1+|z.im|) (hm : 1≤μ)
    (pd : 0<d) (sd : d≤1/2) (hn : 0≤N) (hh : 0≤H)
    (py : Function.Periodic Y (2*π)) (pz : Function.Periodic Z (2*π))
    (dy : ∀ x, HasDerivAt Y (Z x) x)
    (dz : ∀ x, HasDerivAt Z (F x-(z+1)*Y x) x)
    (f : ∀ x, ‖F x‖ ≤ N*(μ+1/(|sin x|+d))+H*(μ+d/(|sin x|+d)^2)) :
    ∀ q, μ*‖Y q‖+‖Z q‖ ≤ 560*(cost d*N+H) := by
  let φ := fun x => N*L d x+H*B d x
  let ψ := fun x => N*Ld d x+H*Bd d x
  have h (x : ℝ) : HasDerivAt φ (ψ x) x :=
    ((dL pd x).const_mul N).add ((dB pd x).const_mul H)
  have m (x : ℝ) : |φ x| ≤ cost d*N+2*H := by
    unfold φ
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hn,abs_of_nonneg hh]
    linarith [mul_le_mul_of_nonneg_left (size_L pd sd x) hn,
      mul_le_mul_of_nonneg_left (size_B d x) hh]
  have c := cost_ge pd sd
  have cp := le_trans zero_le_one c
  have b (x : ℝ) : ‖F x‖ ≤ μ*(2*cost d*N+4*H)+ψ x := by
    unfold ψ
    linarith [f x,mul_le_mul_of_nonneg_left (pay_L pd sd x) hn,
      mul_le_mul_of_nonneg_left (pay_B pd sd x) hh,
      mul_le_mul_of_nonneg_right hm hh,
      mul_le_mul_of_nonneg_right hm (mul_nonneg cp hn),
      mul_le_mul_of_nonneg_right c (show 0≤μ*N by positivity)]
  intro q
  refine (Damped.helmholtz hz mu (show 0≤2*cost d*N+4*H by positivity)
    py pz dy dz h m b q).trans ?_
  linarith [mul_nonneg cp hn]
end Peaks

end

end MigrationGeometry.Density
