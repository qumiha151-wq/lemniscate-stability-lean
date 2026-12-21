import Migration.Carrier.WaveClock

/-! # Rescale the elliptic travel time to an exact period of two pi -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

def timeMap : ℝ ≃o ℝ := clock_mono.orderIsoOfSurjective clock clock_onto

def frequency := clock π / π
def stress := 2 * frequency^2
def phase (s : ℝ) := timeMap.symm (frequency*s)

theorem frequency_pos : 0 < frequency :=
  div_pos (clock_zero ▸ clock_mono pi_pos) pi_pos

theorem stress_pos : 0 < stress := mul_pos two_pos (pow_pos frequency_pos _)

@[simp] theorem phase_read (s : ℝ) : clock (phase s) = frequency*s :=
  timeMap.apply_symm_apply _

@[simp] theorem phase_zero : phase 0 = 0 := by
  apply clock_mono.injective
  rw [phase_read,mul_zero,clock_zero]

theorem phase_step (s : ℝ) : phase (s+π) = phase s + π := by
  apply clock_mono.injective
  rw [phase_read,clock_step,phase_read,mul_add,frequency,div_mul_cancel₀ _ pi_ne_zero]

@[simp] theorem phase_pi : phase π = π := by simpa using phase_step 0

theorem phase_two (s : ℝ) : phase (s+2*π) = phase s + 2*π := by
  rw [two_mul,← add_assoc,phase_step,phase_step,add_assoc]

theorem phase_mono : StrictMono phase :=
  timeMap.symm.strictMono.comp (fun _ _ h => mul_lt_mul_of_pos_left h frequency_pos)

theorem phase_d (s : ℝ) : HasDerivAt phase (frequency*gear (phase s)) s := by
  have v (x : ℝ) : HasDerivAt (fun y => timeMap.symm y) (gear (timeMap.symm x)) x := by
    have j := clock_d (timeMap.symm x)
    have p := (inv_pos.mpr (gear_pos (timeMap.symm x))).ne'
    have q := HasDerivAt.of_local_left_inverse timeMap.symm.continuous.continuousAt j p
      (Eventually.of_forall (fun y => timeMap.apply_symm_apply y))
    rw [tick,inv_inv] at q
    exact q
  apply ((v _).comp s ((hasDerivAt_id' s).const_mul frequency)).congr_deriv
  rw [mul_one,mul_comm]
  rfl

theorem phase_first {s : ℝ} (h : s ∈ Ioo 0 π) : phase s ∈ Ioo 0 π :=
  ⟨phase_zero ▸ phase_mono h.1,phase_pi ▸ phase_mono h.2⟩

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.phase_step
#print axioms MigrationGeometry.Carrier.phase_d
