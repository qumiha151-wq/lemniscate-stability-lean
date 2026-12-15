import Migration.SeedMean

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed
open PhysicalModes GeometricRate Support
open AngleRecovery.Parametric
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def OddWaves (q : ℝ → ℝ) : Prop := ∀ x, q (x+Real.pi) = -q x

variable {q : ℝ → ℝ} {P : ℝ → ℂ}

theorem OddWaves.perturbation (o : OddWaves q) (a : ℝ) : OddWaves (perturb q a) := by
  intro x
  rw [perturb,o,Real.sin_add_pi,perturb]
  ring

theorem OddWaves.imaginary (o : OddWaves q) (c : Continuous q) (a : ℝ) :
    (average (seedDir q a)).im = 0 := by
  let z := fun x => (seedDir q a x).im
  have d : Continuous (seedDir q a) := (cseed c).comp (continuous_const.prodMk continuous_id)
  have cz : Continuous z := Complex.continuous_im.comp d
  have anti (x : ℝ) : z (x+Real.pi) = -z x := by
    have e : seedDir q a (x+Real.pi) = star (seedDir q a x) := by
      simp [seedDir,direction,o.perturbation a x,← Complex.exp_conj]
    unfold z
    rw [e]
    simp
  have shift := intervalIntegral.integral_comp_add_right z Real.pi (a:=0) (b:=Real.pi)
  simp only [anti,zero_add,intervalIntegral.integral_neg] at shift
  have e : (∫ x in (0:ℝ)..period,z x) = 0 := by
    unfold period
    rw [show (2:ℝ)*Real.pi=Real.pi+Real.pi by ring,
      ← intervalIntegral.integral_add_adjacent_intervals (cz.intervalIntegrable (μ:=volume) 0 Real.pi)
        (cz.intervalIntegrable (μ:=volume) Real.pi (Real.pi+Real.pi)),← shift]
    ring
  have r := Complex.imCLM.intervalIntegral_comp_comm (a:=0) (b:=period)
    (μ:=volume) (d.intervalIntegrable ..)
  rw [average,Complex.smul_im]
  have m : (∫ x in (0:ℝ)..period, seedDir q a x).im = 0 := r.symm.trans e
  rw [m,smul_zero]

theorem Fits.closure (h : Fits q P) (o : OddWaves q)
    (tiny : |(average P).re| ≤ 1/10^6) (sign : (average (shift P)).re ≤ -2/5) :
    ∃ a, |a| ≤ 1/10^5 ∧ average (seedDir q a) = 0 := by
  obtain ⟨a,b,e⟩ := h.choose tiny sign
  exact ⟨a,b,Complex.ext e (o.imaginary h.diff.continuous a)⟩

end MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.OddWaves.perturbation
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.OddWaves.imaginary
#print axioms MigrationGeometry.RestartDuhamel.ExactInitial.Packed.Seed.Fits.closure
