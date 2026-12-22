import Migration.Carrier.TwoModes.TranslationSamples
import Migration.Carrier.PhaseLinear.DilationInverse

/-! # The two recovered translations as a bounded macro input -/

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f h : ℤ → E}

variable [CompleteSpace E] (D : JacobiBasis 0)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {u v : ℤ → ℤ → E}

theorem project_linear (a : Mixed wt k wt j u) (b : Mixed wt k wt j v) (z : ℂ) :
    Frozen.project D (z • u + v) = z • Frozen.project D u + Frozen.project D v := by
  have t : |(0:ℝ)| ≤ 1 := by simp
  unfold Frozen.project
  rw [Frozen.resolve_linear D t a b z]
  exact Frozen.restore_linear D t (Frozen.resolve_bound D t a).1 (Frozen.resolve_bound D t b).1 z

theorem project_map (a : Mixed wt k wt j u) (L : E →L[ℂ] F) (n l : ℤ) :
    L (project0 D (u n) l) = project0 D (L ∘ u n) l := by
  have t : |(0:ℝ)| ≤ 1 := by simp
  change L (Frozen.project D u n l) = Frozen.project D (fun m => L ∘ u m) n l
  unfold Frozen.project
  rw [Frozen.resolve_map D t a L]
  exact Frozen.restore_map D t (Frozen.resolve_bound D t a).1 L n l

namespace Samples
variable (S : Samples)

theorem channel_map (a : Mixed wt k wt j u) (L : E →L[ℂ] F) (i : Bool) (n : ℤ) :
    L (S.channel D i (u n)) = S.channel D i (L ∘ u n) := by
  simp only [channel,read,part,map_sub,map_smul,Pi.sub_apply,project_map D a,
    Function.comp_apply]

theorem channel_linear (a : Mixed wt k wt j u) (b : Mixed wt k wt j v) (z : ℂ)
    (i : Bool) (n : ℤ) :
    S.channel D i ((z • u + v) n) = z • S.channel D i (u n) + S.channel D i (v n) := by
  have w (l) : part D ((z • u + v) n) l = z • part D (u n) l + part D (v n) l := by
    change (z • u + v) n l - Frozen.project D (z • u + v) n l =
      z • (u n l - Frozen.project D u n l) + (v n l - Frozen.project D v n l)
    rw [project_linear D a b z]
    simp only [Pi.add_apply,Pi.smul_apply,smul_sub,add_sub_add_comm]
  simp only [channel,read,w,smul_add,smul_sub,smul_comm _ z,add_sub_add_comm]

end Samples

end

/-! ## The two amplitude sequences have controlled absolute sums -/

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f h : ℤ → E}

variable [CompleteSpace E] (D : JacobiBasis 0)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {u v : ℤ → ℤ → E}

namespace Samples
variable (S : Samples)

def rows (u : ℤ → ℤ → E) (i : Bool × ℤ) := S.channel D i.1 (u i.2)

def cost (j : ℕ) := S.size false j + S.size true j

theorem cost_nn (j : ℕ) : 0 ≤ S.cost j := add_nonneg (S.size_nn ..) (S.size_nn ..)

theorem one_bound (a : Mixed wt 0 wt j u) (i : Bool) :
    Summable (fun m => ‖S.rows D u (i,m)‖) ∧
    ∑' m, ‖S.rows D u (i,m)‖ ≤ S.size i j * mixedNorm wt 0 wt j u := by
  have e (m : ℤ) : ‖S.rows D u (i,m)‖ ≤ S.size i j * (wt m ^ 0 * orderNorm wt j (u m)) := by
    rw [pow_zero,one_mul]
    exact S.channel_bound D (a.row m) i
  have t := a.total.mul_left (S.size i j)
  have w := t.of_nonneg_of_le (fun m => norm_nonneg _) e
  exact ⟨w,(w.tsum_le_tsum e t).trans_eq (tsum_mul_left ..)⟩

theorem both_bound (a : Mixed wt 0 wt j u) :
    Summable (fun i => ‖S.rows D u i‖) ∧
    ∑' i, ‖S.rows D u i‖ ≤ S.cost j * mixedNorm wt 0 wt j u := by
  have e : Summable (fun i => ‖S.rows D u i‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun i => (S.one_bound D a i).1,(hasSum_fintype _).summable⟩
  refine ⟨e,?_⟩
  rw [e.tsum_prod,tsum_bool,cost,add_mul]
  exact add_le_add (S.one_bound D a false).2 (S.one_bound D a true).2

end Samples

end

/-! ## Deliver the recovered translations directly in the domain of the macro inverse -/

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f h : ℤ → E}

variable [CompleteSpace E] (D : JacobiBasis 0)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {u v : ℤ → ℤ → E}

open Macro

def bundle (x : Slot → E) : DataSum E := ∑' i, put i (x i)

theorem bundle_get {x : Slot → E} (u : Summable (fun i => ‖x i‖)) (i : Slot) :
    get i (bundle x) = x i := by
  have r : Summable (fun i => put i (x i)) :=
    Summable.of_norm_bounded u fun i => (put_norm i _).le
  apply ((get i).hasSum r.hasSum).unique
  apply (hasSum_ite_eq i (x i)).congr_fun
  intro m
  rw [get_put]
  by_cases h : m = i
  · simp [h]
  simp [h,Ne.symm h]

namespace Samples
variable (S : Samples)

def input (u : ℤ → ℤ → E) := bundle (S.rows D u)

theorem input_get (a : Mixed wt 0 wt j u) (i : Slot) :
    get i (S.input D u) = S.channel D i.1 (u i.2) :=
  bundle_get (S.both_bound D a).1 _

theorem input_bound (a : Mixed wt 0 wt j u) :
    ‖S.input D u‖ ≤ S.cost j * mixedNorm wt 0 wt j u := by
  obtain ⟨s,h⟩ := S.both_bound D a
  rw [← (data_size _).tsum_eq]
  simp only [S.input_get D a]
  exact h

theorem complete (a : Mixed wt 0 wt j u) (m l : ℤ) :
    X l • get (false,m) (S.input D u) + Y l • get (true,m) (S.input D u) +
      Frozen.project D u m l = u m l := by
  rw [S.input_get D a,S.input_get D a]
  exact S.split D (a.row m) l

end Samples

end

/-! ## Linearity and consistency of the two-component source -/

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f h : ℤ → E}

variable [CompleteSpace E] (D : JacobiBasis 0)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {u v : ℤ → ℤ → E}

open Macro PhaseLinear
namespace Samples
variable (S : Samples)

theorem input_linear (a : Mixed wt 0 wt j u) (b : Mixed wt 0 wt j v) (z : ℂ) :
    S.input D (z • u + v) = z • S.input D u + S.input D v := by
  have t : Summable (fun i => ‖S.rows D (z • u + v) i‖) := by
    apply (((S.both_bound D a).1.mul_left ‖z‖).add (S.both_bound D b).1).of_nonneg_of_le
      (fun _ => norm_nonneg _)
    intro i
    simp only [rows,S.channel_linear D a b]
    exact (norm_add_le ..).trans_eq (by rw [norm_smul])
  apply data_ext
  intro i
  rw [map_add,map_smul,S.input_get D a,S.input_get D b,input,bundle_get t]
  exact S.channel_linear D a b _ _ _

theorem input_map (a : Mixed wt 0 wt j u) (L : E →L[ℂ] F) :
    S.input D (fun m => L ∘ u m) = lift L (S.input D u) := by
  have t : Summable (fun i => ‖S.rows D (fun m => L ∘ u m) i‖) := by
    apply ((S.both_bound D a).1.mul_left ‖L‖).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro i
    simp only [rows,← S.channel_map D a]
    exact L.le_opNorm _
  apply data_ext
  intro i
  rw [lift_get,S.input_get D a,input,bundle_get t]
  exact (S.channel_map D a _ _ _).symm

end Samples

end

end TwoModes

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TwoModes.project_linear
#print axioms MigrationGeometry.Carrier.TwoModes.project_map
#print axioms MigrationGeometry.Carrier.TwoModes.Samples.channel_linear
#print axioms MigrationGeometry.Carrier.TwoModes.Samples.channel_map
#print axioms MigrationGeometry.Carrier.TwoModes.Samples.one_bound
#print axioms MigrationGeometry.Carrier.TwoModes.Samples.both_bound
#print axioms MigrationGeometry.Carrier.TwoModes.Samples.input_get
#print axioms MigrationGeometry.Carrier.TwoModes.Samples.input_bound
#print axioms MigrationGeometry.Carrier.TwoModes.Samples.complete
#print axioms MigrationGeometry.Carrier.TwoModes.Samples.input_linear
#print axioms MigrationGeometry.Carrier.TwoModes.Samples.input_map
