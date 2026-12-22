import Migration.Carrier.TwoModes.TranslationInput
import Migration.Carrier.PhaseLinear.TranslationSource

/-! # Uniform macro response in physical time to any translation input -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TwoModes

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

open Macro MovingFrame PhaseLinear
variable {A B a b σ K : ℝ} {H : Tangent}
  (g : Dilation A B a b σ) (L : PhaseLinear.Source H A B) (G : Solver H.system A B)

def supIn : ContinuousData a b →L[ℂ] ContinuousData a b :=
  (lift g.path).comp (L.cont.comp (lift g.inv.path))

def massIn : IntegralData a b →L[ℂ] IntegralData a b :=
  (lift g.mass).comp (L.mass.comp (lift g.inv.mass))

def normCost (L : PhaseLinear.Source H A B) := max ‖L.cont‖ ‖L.mass‖

theorem cost_nn : 0 ≤ normCost L := (norm_nonneg L.cont).trans (le_max_left ‖L.cont‖ ‖L.mass‖)

theorem supIn_bound (f : ContinuousData a b) : ‖supIn g L f‖ ≤ normCost L * ‖f‖ := by
  rw [supIn,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,g.continuous_norm]
  apply (L.cont.le_opNorm _).trans
  rw [g.inv.continuous_norm]
  exact mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)

theorem massIn_bound (f : IntegralData a b) : ‖massIn g L f‖ ≤ normCost L * ‖f‖ := by
  rw [massIn,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,g.integral_norm]
  apply (mul_le_mul_of_nonneg_left (L.mass.le_opNorm _) (inv_pos.mpr g.pos).le).trans
  rw [g.integral_inv_norm,mul_left_comm ‖L.mass‖,inv_mul_cancel_left₀ g.pos.ne']
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)

theorem input_agrees (f : ContinuousData a b) :
    massIn g L (lift (incl a b) f) = lift (incl a b) (supIn g L f) := by
  apply data_ext
  intro i
  rw [massIn,supIn]
  simp only [ContinuousLinearMap.comp_apply,g.commutes (lift_spec (incl A B)),L.agrees,lift_get,
    Dilation.mass_incl]

end

/-! ## Fourier rows of the source on the physical time scale -/

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

open Macro MovingFrame PhaseLinear
variable {A B a b σ K : ℝ} {H : Tangent}
  (g : Dilation A B a b σ) (L : PhaseLinear.Source H A B) (G : Solver H.system A B)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Scale a b E} (V : Times S)

def sourceEntry (H : Tangent) (A B : ℝ) (i j : Slot) :=
  block A B 0 H.multiply.mat i j

def Acts (H : Tangent) (f u : DataSum E) :=
  ∀ i, HasSum (fun j => V.op (g.path (sourceEntry H A B i j)) (get j f)) (get i u)

theorem path_source (f : ContinuousData a b) :
    Acts g (supTimes a b) H f (supIn g L f) := by
  intro i
  rw [supIn,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,lift_get]
  have u := L.cont_term.paths (lift g.inv.path f) i
  simp only [raw_zero] at u
  apply (g.path.hasSum u).congr_fun
  intro j
  rw [g.pull_mul,g.pull_zero]
  rfl

theorem mass_mul (u : Paths A B) (f : Data A B) :
    g.mass (timeMul u f) = timeMul (g.path u) (g.mass f) := by
  refine dense_identity (g.mass.continuous.comp (timeMul u).continuous)
    ((timeMul (g.path u)).continuous.comp g.mass.continuous) ?_ f
  intro y
  simp only [Function.comp_apply,g.mass_incl,timeMul_incl,g.pull_mul]

theorem integral_source (f : IntegralData a b) :
    Acts g (massTimes a b) H f (massIn g L f) := by
  intro i
  rw [massIn,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,lift_get]
  have u := L.mass_term.row (lift g.inv.mass f) i
  simp only [raw_zero] at u
  apply (g.mass.hasSum u).congr_fun
  intro j
  exact ((mass_mul g (sourceEntry H A B i j) _).trans
    (congrArg (timeMul (g.path (sourceEntry H A B i j))) (g.mass_zero f j))).symm

end

/-! ## Combine the source and the spatial matrix in one row equation -/

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

open Macro MovingFrame PhaseLinear
variable {A B a b σ K : ℝ} {H : Tangent}
  (g : Dilation A B a b σ) (L : PhaseLinear.Source H A B) (G : Solver H.system A B)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Scale a b E} (V : Times S)

variable {f u : DataSum E} {y : Slot → Paths a b} {z : Slot → E}

def responseEntry (H : Tangent) (f w : Slot → E) (i j : Slot) :=
  V.op (g.path (sourceEntry H A B i j)) (f j) +
    V.op (g.path (H.system.coeff A B i j)) (w j)

structure Solves (H : Tangent) (f : DataSum E) (y : Slot → Paths a b) (z : Slot → E)
    (M : ℝ) : Prop where
  motion : ∀ i, Evolves ((σ:ℂ)⁻¹ • y i) (S.into (z i))
  rows : ∀ i, HasSum (responseEntry g V H (fun j => get j f) (S.out ∘ y) i) (z i)
  velocity : OrderSum size 0 z
  order : OrderSum size 2 (S.out ∘ y)
  bound : orderNorm size 0 z + orderNorm size 2 (S.out ∘ y) ≤ M

theorem compose_source {M : ℝ} (w : Acts g V H f u)
    (r : g.Equation H.system V u y z) (p : Dilation.Bounded S K u y z)
    (e : K * ‖u‖ ≤ M) :
    Solves g V H f y z M where
  motion := r.motion
  rows i := by
    have t := (w i).add (r.rows i)
    rw [add_sub_cancel] at t
    exact t
  velocity := p.1
  order := p.2.1
  bound := p.2.2.trans e

end

/-! ## Output in physical time for a prescribed two-component profile -/

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

open Macro MovingFrame PhaseLinear
variable {A B a b σ K : ℝ} {H : Tangent}
  (g : Dilation A B a b σ) (L : PhaseLinear.Source H A B) (G : Solver H.system A B)

variable {D : JacobiBasis 0} {R : Samples}

def cy (f : ContinuousData a b) (i : Slot) := g.supY G i (supIn g L f)
def cz (f : ContinuousData a b) (i : Slot) := g.supZ G i (supIn g L f)
def my (f : IntegralData a b) (i : Slot) := g.massY G i (massIn g L f)
def mz (f : IntegralData a b) (i : Slot) := g.massZ G i (massIn g L f)

theorem common (f : ContinuousData a b) :
    my g L G (lift (incl a b) f) = cy g L G f ∧
    mz g L G (lift (incl a b) f) = incl a b ∘ cz g L G f := by
  unfold my mz cy cz
  rw [input_agrees]
  exact ⟨funext fun i => (g.agrees G _ i).1,funext fun i => (g.agrees G _ i).2⟩

variable (h : 0 ≤ K) (t : g.Joint G K)
include h t

theorem continuous_source (f : ContinuousData a b) :
    Solves g (supTimes a b) H f (cy g L G f) (cz g L G f) (K * normCost L * ‖f‖) := by
  obtain ⟨s,v⟩ := t.sup (supIn g L f)
  rw [mul_assoc]
  exact compose_source g _ (path_source g L f) s v
    (mul_le_mul_of_nonneg_left (supIn_bound g L f) h)

theorem integrable_source (f : IntegralData a b) :
    Solves g (massTimes a b) H f (my g L G f) (mz g L G f) (K * normCost L * ‖f‖) := by
  obtain ⟨s,v⟩ := t.mass (massIn g L f)
  rw [mul_assoc]
  exact compose_source g _ (integral_source g L f) s v
    (mul_le_mul_of_nonneg_left (massIn_bound g L f) h)

theorem point_source (f : IntegralData a b) :
    OrderSum size 0 (fun i => (σ:ℂ)⁻¹ • my g L G f i) ∧
    orderNorm size 0 (fun i => (σ:ℂ)⁻¹ • my g L G f i) ≤ K * normCost L * ‖f‖ := by
  obtain ⟨s,v⟩ := t.point (massIn g L f)
  rw [mul_assoc]
  exact ⟨s,v.trans (mul_le_mul_of_nonneg_left (massIn_bound g L f) h)⟩

end

end TwoModes

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TwoModes.supIn_bound
#print axioms MigrationGeometry.Carrier.TwoModes.massIn_bound
#print axioms MigrationGeometry.Carrier.TwoModes.input_agrees
#print axioms MigrationGeometry.Carrier.TwoModes.path_source
#print axioms MigrationGeometry.Carrier.TwoModes.mass_mul
#print axioms MigrationGeometry.Carrier.TwoModes.integral_source
#print axioms MigrationGeometry.Carrier.TwoModes.compose_source
#print axioms MigrationGeometry.Carrier.TwoModes.common
#print axioms MigrationGeometry.Carrier.TwoModes.continuous_source
#print axioms MigrationGeometry.Carrier.TwoModes.integrable_source
#print axioms MigrationGeometry.Carrier.TwoModes.point_source
