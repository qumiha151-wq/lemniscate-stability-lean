import Migration.Carrier.Macro.TotalAdjoint

/-! # Weights are stored in the coefficients of the unweighted Banach space -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

open Frequency Evolution
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

variable {T : Slot → Slot → E →L[ℂ] F} {P : DataSum E →L[ℂ] DataSum F}
  {R : ℝ} {p q : ℕ}

def power (p : ℕ) (i : Slot) : ℂ := (size i : ℂ)^p

theorem power_ne (p : ℕ) (i : Slot) : power p i ≠ 0 :=
  pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (size_pos _).ne')

theorem power_norm (p : ℕ) (i : Slot) : ‖power p i‖ = size i^p := by
  rw [power,norm_pow,Complex.norm_real,Real.norm_of_nonneg (size_pos _).le]

def raw (p : ℕ) (i : Slot) : DataSum E →L[ℂ] E := (power p i)⁻¹ • get i

def encoded (p : ℕ) (i : Slot) (x : E) := put i (power p i • x)

theorem raw_get (p : ℕ) (i : Slot) (x : DataSum E) :
    raw p i x = (power p i)⁻¹ • get i x := rfl

theorem raw_zero (i : Slot) (x : DataSum E) : raw 0 i x = get i x := by
  rw [raw_get,power,pow_zero,inv_one,one_smul]

theorem encoded_zero (i : Slot) (x : E) : encoded 0 i x = put i x := by
  rw [encoded,power,pow_zero,one_smul]

theorem raw_encoded (p : ℕ) (i j : Slot) (x : E) :
    raw p i (encoded p j x) = if i=j then x else 0 := by
  rw [raw_get,encoded,get_put]
  by_cases h : i=j
  · rw [h,if_pos rfl,if_pos rfl,inv_smul_smul₀ (power_ne _ _)]
  rw [if_neg h,if_neg h,smul_zero]

theorem encoded_raw (p : ℕ) (i : Slot) (x : DataSum E) :
    encoded p i (raw p i x) = put i (get i x) := by
  rw [encoded,raw_get,smul_inv_smul₀ (power_ne _ _)]

theorem raw_ext {x y : DataSum E} (p : ℕ) (e : ∀ i, raw p i x = raw p i y) : x=y := by
  apply data_ext
  intro i
  have h := e i
  rw [raw_get,raw_get] at h
  have z := congrArg (fun a => power p i • a) h
  simpa only [smul_inv_smul₀ (power_ne p i)] using z

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.raw_encoded
#print axioms MigrationGeometry.Carrier.Macro.encoded_raw
#print axioms MigrationGeometry.Carrier.Macro.raw_ext
