import Migration.Carrier.StressMoments

/-! # A global right inverse by quadratures with vanishing initial coordinates -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
variable {a b c d x y f g : ℝ → ℝ} {s t : ℝ}


def stretch (f : ℝ → ℝ) := prim (fun s => (2*stress)⁻¹ * (ty s * f s))
def spin (f : ℝ → ℝ) := prim (fun s => stress⁻¹ * (tx s * f s))
def flux (f : ℝ → ℝ) (s : ℝ) := stretch f s + k s*(f s/(2*stress^2))
def run (f : ℝ → ℝ) := prim (fun s => flux f s * tx s - spin f s * ty s)
def rise (f : ℝ → ℝ) := prim (fun s => flux f s * ty s + spin f s * tx s)

theorem stretch_cont (c : Continuous f) : Continuous (stretch f) :=
  prim_cont (continuous_const.mul (ty_cont.mul c))

theorem spin_cont (c : Continuous f) : Continuous (spin f) :=
  prim_cont (continuous_const.mul (tx_cont.mul c))

theorem flux_cont (c : Continuous f) : Continuous (flux f) :=
  (stretch_cont c).add (k_cont.mul (c.div_const _))

theorem forced (c : Continuous f) : Chart f (stretch f) (spin f) (run f) (rise f) := by
  constructor
  · intro s
    apply (prim_d (continuous_const.mul (ty_cont.mul c)) s).congr_deriv
    simp only [Pi.mul_apply,ty]
    ring
  · intro s
    apply (prim_d (continuous_const.mul (tx_cont.mul c)) s).congr_deriv
    simp only [Pi.mul_apply,tx]
    have h := stress_pos
    field_simp
  · exact prim_d (((flux_cont c).mul tx_cont).sub ((spin_cont c).mul ty_cont))
  exact prim_d (((flux_cont c).mul ty_cont).add ((spin_cont c).mul tx_cont))

theorem force_period (c : Continuous f) (q : Function.Periodic f (2*π)) (z : Balanced f) :
    Function.Periodic (flux f) (2*π) ∧ Function.Periodic (spin f) (2*π) := by
  have t : Function.Periodic (stretch f) (2*π) := by
    apply prim_period (f := fun r => (2*stress)⁻¹ * (ty r * f r)) (continuous_const.mul (ty_cont.mul c))
    · intro s; simp only [ty_period s,q s]
    rw [prim_scale,show prim (fun r => ty r * f r) (2*π) = 0 from z.1,mul_zero]
  refine ⟨fun s => by rw [flux,flux,t s,k_period s,q s],?_⟩
  apply prim_period (f := fun r => stress⁻¹ * (tx r * f r)) (continuous_const.mul (tx_cont.mul c))
  · intro s; simp only [tx_period s,q s]
  rw [prim_scale,show prim (fun r => tx r * f r) (2*π) = 0 from z.2,mul_zero]

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.forced
#print axioms MigrationGeometry.Carrier.force_period
