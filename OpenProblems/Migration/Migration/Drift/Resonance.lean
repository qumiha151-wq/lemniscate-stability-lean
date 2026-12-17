import Migration.Drift.Modes

/-! Integer frequency selection and time integration. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Drift
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open MeasureTheory Real
open scoped Interval

theorem avg_add (L : ℝ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg L (fun x => f x + g x) = avg L f + avg L g := by
  rw [avg, intervalIntegral.integral_add (hf.intervalIntegrable ..) (hg.intervalIntegrable ..),
    mul_add, avg, avg]

/-- Endpoint cancellation for a sinusoidal primitive of nonzero integer frequency. -/
theorem avg_cos_neq (k : ℤ) (θ : ℝ) (hk : k ≠ 0) :
    avg (2*π) (fun x => cos ((k:ℝ)*x + θ)) = 0 := by
  have h : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have q : (0:ℝ) < 2*π := by positivity
  refine Eq.trans ?_ (avg_const q 0)
  refine avg_flux (flux := fun x => sin ((k:ℝ)*x + θ) / k) (by fun_prop) continuous_const ?_ ?_
  · intro x
    refine (((((hasDerivAt_id' x).const_mul (k:ℝ)).add_const θ).sin).div_const
      (k:ℝ)).congr_deriv ?_
    rw [mul_one,sub_zero,mul_div_cancel_right₀ _ h]
  · rw [mul_zero,zero_add,add_comm _ θ,Real.sin_periodic.int_mul k θ]

theorem avg_mixed_cos (i j k : ℕ) (α β γ : ℝ) :
    avg (2*π) (fun x => cos (((i:ℝ)*x+α) + ((j:ℝ)*x+β) - ((k:ℝ)*x+γ))) =
      if i+j=k then cos (α+β-γ) else 0 := by
  split
  next h =>
    rw [← h]
    convert avg_const (show 0 < 2*π by positivity) (cos (α+β-γ)) using 2
    funext x
    push_cast
    congr 1
    ring
  next h =>
    have hh : (i:ℤ)+j-k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    convert avg_cos_neq ((i:ℤ)+j-k) (α+β-γ) hh using 2
    funext x
    push_cast
    congr 1
    ring

theorem avg_plus_cos (i j k : ℕ) (α β γ : ℝ) (hi : 0 < i) :
    avg (2*π) (fun x => cos (((i:ℝ)*x+α) + ((j:ℝ)*x+β) + ((k:ℝ)*x+γ))) = 0 := by
  convert avg_cos_neq ((i:ℤ)+j+k) (α+β+γ) (by positivity) using 2
  funext x
  push_cast
  congr 1
  ring

theorem cos_product (α β γ : ℝ) :
    cos α * cos β * cos γ =
      (1/4:ℝ) * (cos (α+β+γ) + cos (α+β-γ) + cos (β+γ-α) + cos (γ+α-β)) := by
  simp only [Real.cos_add,Real.cos_sub,Real.sin_add]
  ring

namespace Mode
variable (m n l : Mode)

def matchPhase := if m.k + n.k = l.k then cos (m.θ + n.θ - l.θ) else 0

def resonance := matchPhase m n l + matchPhase n l m + matchPhase l m n

theorem avg_triple :
    avg (2*π) (fun x => cos (m.angle x) * cos (n.angle x) * cos (l.angle x)) =
      (1/4:ℝ) * resonance m n l := by
  simp_rw [cos_product]
  rw [avg_smul]
  unfold angle w resonance matchPhase
  rw [avg_add _ (by fun_prop) (by fun_prop),
    avg_add _ (by fun_prop) (by fun_prop),avg_add _ (by fun_prop) (by fun_prop),
    avg_plus_cos _ _ _ _ _ _ m.hk, zero_add, avg_mixed_cos,avg_mixed_cos,avg_mixed_cos]

end Mode

end

section

open MeasureTheory Real
open scoped Interval

namespace Mode

variable (m n l : Mode)

/-- Individual exponential rate, signed coefficient, and integrated term in Q₃. -/
def speed := m.w^4 + n.w^4 + l.w^4
def coeff := (m.w*n.w*l.w)^2 * (m.a*n.a*l.a) * resonance m n l / 8
def term := coeff m n l / speed m n l

def piece (s : ℝ) := (-2 * coeff m n l) * exp (-speed m n l * s)
def product (s x : ℝ) := m.u 0 s x * n.u 0 s x * l.u 0 s x

theorem speed_pos : 0 < speed m n l := by
  have hm := m.pos
  unfold speed; positivity

theorem product_cont (s : ℝ) : Continuous (product m n l s) := by
  unfold product u angle
  fun_prop

theorem product_avg (s : ℝ) :
    avg (2*π) (product m n l s) = piece m n l s := by
  have e : product m n l s = fun x =>
      ((-(m.w^2) * m.amp 0 s) * (-(n.w^2) * n.amp 0 s) * (-(l.w^2) * l.amp 0 s)) *
      (cos (m.angle x) * cos (n.angle x) * cos (l.angle x)) := by
    funext x
    unfold product u; ring
  rw [e,avg_smul,avg_triple]
  simp only [amp,piece,coeff,speed,mul_zero,zero_sub]
  rw [show -(m.w^4+n.w^4+l.w^4)*s = (-(m.w^4*s)+ -(n.w^4*s))+ -(l.w^4*s) by ring,
    Real.exp_add,Real.exp_add]
  ring

theorem piece_int : IntegrableOn (piece m n l) (Ioi (0:ℝ)) :=
  (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (speed_pos m n l)) 0).const_mul _

theorem piece_mass : mass (piece m n l) = -2 * term m n l := by
  unfold mass piece term
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr (speed_pos m n l)),
    mul_zero,Real.exp_zero,neg_div_neg_eq]
  ring

/-- The heat and plate symbols agree on a resonant triple after squaring. -/
theorem resonant_symbol (h : m.k + n.k = l.k) :
    2 * speed m n l = (m.w^2 + n.w^2 + l.w^2)^2 := by
  unfold speed w
  rw [← h,Nat.cast_add]
  ring

end Mode

end

end MigrationGeometry.Drift
