import Migration.Carrier.PhaseLinear.TimeDilation

/-! # Time rescaling on the two-component coefficient spaces -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace PhaseLinear

section

open Frequency Evolution Macro MovingFrame
variable {a b d t x ε : ℝ} {Y : ℝ → ℝ → ℂ}

variable {A B σ : ℝ}

variable {E H W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

def lift (T : E →L[ℂ] H) : DataSum E →L[ℂ] DataSum H :=
  Classical.choose (lift_exists 0 T)

theorem lift_spec (T : E →L[ℂ] H) : Lifts 0 T (lift T) :=
  Classical.choose_spec (lift_exists 0 T)

theorem lift_get (T : E →L[ℂ] H) (x : DataSum E) (i : Slot) :
    get i (lift T x) = T (get i x) :=
  (lift_spec T).plain x i

theorem lift_raw (T : E →L[ℂ] H) (k : ℕ) (x : DataSum E) (i : Slot) :
    raw k i (lift T x) = T (raw k i x) :=
  (lift_spec T).raw_map k x i

theorem lift_norm (T : E →L[ℂ] H) {c : ℝ} (e : ∀ z, ‖T z‖ = c * ‖z‖) (x : DataSum E) :
    ‖lift T x‖ = c * ‖x‖ := by
  apply (data_size _).unique
  apply ((data_size x).mul_left c).congr_fun
  intro i
  rw [lift_get,e]

theorem lift_inverse [CompleteSpace E] (T : E →L[ℂ] H) (U : H →L[ℂ] E)
    (e : ∀ z, U (T z) = z) (x : DataSum E) : lift U (lift T x) = x := by
  apply data_ext
  intro i
  rw [lift_get,lift_get,e]

end

/-! ## Sharp scaling, commuting inclusion and inverse identities in the coefficient spaces -/

section

open Frequency Evolution Macro MovingFrame
variable {a b d t x ε : ℝ} {Y : ℝ → ℝ → ℂ}

variable {A B σ : ℝ}

namespace Dilation
variable (g : Dilation A B a b σ)

theorem continuous_norm (f : ContinuousData A B) : ‖lift g.path f‖ = ‖f‖ := by
  rw [lift_norm g.path (c:=1) (fun v => by rw [path_norm,one_mul]),one_mul]

theorem integral_norm (f : IntegralData A B) : ‖lift g.mass f‖ = σ⁻¹ * ‖f‖ :=
  lift_norm g.mass g.mass_norm f

theorem integral_inv_norm (f : IntegralData a b) : ‖lift g.inv.mass f‖ = σ * ‖f‖ :=
  lift_norm g.inv.mass g.mass_inv_norm f

theorem commutes {J : ContinuousData A B →L[ℂ] IntegralData A B} (j : Lifts 0 (incl A B) J)
    (f : ContinuousData a b) : lift g.inv.mass (lift (incl a b) f) = J (lift g.inv.path f) := by
  apply data_ext
  intro i
  rw [lift_get,lift_get,mass_incl,j.plain,lift_get]

theorem pull_mul (x y : Paths A B) : g.path (x*y) = g.path x * g.path y := rfl

theorem pull_zero (f : ContinuousData a b) (i : Slot) :
    g.path (get i (lift g.inv.path f)) = get i f := by
  rw [lift_get,path_right]

theorem mass_zero (f : IntegralData a b) (i : Slot) :
    g.mass (get i (lift g.inv.mass f)) = get i f := by
  rw [lift_get,mass_right]

end Dilation

end

/-! ## Exact rescaling of every coefficient order -/

section

open Frequency Evolution Macro MovingFrame
variable {a b d t x ε : ℝ} {Y : ℝ → ℝ → ℂ}

variable {A B σ : ℝ}

variable {E H W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

omit [NormedSpace ℂ E] [NormedSpace ℂ H] [CompleteSpace H] in
theorem order_ratio {ι : Type*} {w : ι → ℝ} {k : ℕ} {f : ι → E} {g : ι → H}
    {c : ℝ} (s : OrderSum w k f) (u : ∀ i, ‖g i‖ = c * ‖f i‖) :
    OrderSum w k g ∧ orderNorm w k g = c * orderNorm w k f := by
  have r : HasSum (fun i => w i^k * ‖g i‖) (c * orderNorm w k f) := by
    apply (s.hasSum.mul_left c).congr_fun
    intro i
    rw [u,mul_left_comm]
  exact ⟨r.summable,r.tsum_eq⟩

namespace Dilation
variable (g : Dilation A B a b σ) {ι : Type*} {w : ι → ℝ} {k : ℕ}

theorem path_order {f : ι → Paths A B} (s : OrderSum w k f) :
    OrderSum w k (g.path ∘ f) ∧ orderNorm w k (g.path ∘ f) = orderNorm w k f := by
  have u := order_ratio (g:=g.path ∘ f) (c:=1) s (fun i => by rw [Function.comp_apply,
    path_norm,one_mul])
  rwa [one_mul] at u

theorem mass_order {f : ι → Data A B} (s : OrderSum w k f) :
    OrderSum w k (g.mass ∘ f) ∧ orderNorm w k (g.mass ∘ f) = σ⁻¹ * orderNorm w k f :=
  order_ratio s fun _ => g.mass_norm _

end Dilation

end

end PhaseLinear

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.PhaseLinear.lift_raw
#print axioms MigrationGeometry.Carrier.PhaseLinear.lift_norm
#print axioms MigrationGeometry.Carrier.PhaseLinear.lift_inverse
#print axioms MigrationGeometry.Carrier.PhaseLinear.Dilation.continuous_norm
#print axioms MigrationGeometry.Carrier.PhaseLinear.Dilation.integral_norm
#print axioms MigrationGeometry.Carrier.PhaseLinear.Dilation.commutes
#print axioms MigrationGeometry.Carrier.PhaseLinear.order_ratio
#print axioms MigrationGeometry.Carrier.PhaseLinear.Dilation.path_order
#print axioms MigrationGeometry.Carrier.PhaseLinear.Dilation.mass_order
