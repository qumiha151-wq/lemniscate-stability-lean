import LengthGrowth.ActualFlow.StripAlgebra

/-! Subtracting the mean before integrating produces a primitive that
vanishes at both ends and reverses the parity of the integrand. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a T : ℝ} {n : ℕ} {i j k m : Bool} {f g : ℝ → ℝ → ℝ}

def stripPrimitive (f : ℝ → ℝ → ℝ) (t z : ℝ) :=
  (∫ x in (0:ℝ)..z, f t x) - z*(∫ x in (0:ℝ)..1, f t x)

theorem Strip.primitive (h : Strip a T n false false f)
    (hf : Continuous (Function.uncurry f)) :
    Strip a T (n+1) true true (stripPrimitive f) := by
  let c := fun t => ∫ x in (0:ℝ)..1, f t x
  have hc : Continuous c := (moving_integral hf).comp (continuous_id'.prodMk continuous_const)
  have hg := h.sub (Strip.constant a T n hc)
  have h₀ : StripZero a T true true (stripPrimitive f) := by
    refine ⟨((moving_integral hf).sub (continuous_snd.mul (hc.comp continuous_fst))).continuousOn,
      fun _ _ _ => ?_,fun _ _ _ => ?_⟩ <;> simp [stripPrimitive]
  refine Strip.of_step h₀ ?_ hg
  intro t _ z _
  have hv := hf.uncurry_left t
  have he := intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable (0:ℝ) z)
    hv.stronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt
  have hd := he.sub ((hasDerivAt_id' z).mul_const (c t))
  rw [one_mul] at hd
  exact hd.hasDerivWithinAt

theorem Strip.scalar (h : Strip a T n i j f) {c : ℝ → ℝ} (hc : Continuous c) :
    Strip a T n i j (fun t z => c t * f t z) := by
  have hd := (Strip.constant a T n hc).mul h
  simp only [Bool.false_xor] at hd
  exact hd

theorem Strip.square (h : Strip a T n i j f) :
    Strip a T n false false (fun t z => (f t z)^2) := by
  have hh := h.mul h
  have e : Strip a T n false false (f*f) := by simpa using hh
  exact e.congr fun t _ z _ => (sq (f t z)).symm

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.Strip.primitive
