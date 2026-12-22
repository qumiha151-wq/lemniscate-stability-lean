import Migration.Carrier.Evolution.KernelEnvelope

/-! # Simultaneous integral, uniform and integral-to-uniform estimates before summing time coefficients -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Evolution
open Frequency
variable {A B d a b σ ν t s : ℝ} {c : ℝ × ℝ → ℝ} {n : ℤ}
  {f : ℝ → ℂ} {k : ℕ} {M : ℤ → ℝ}

def waveResponse (c : ℝ × ℝ → ℝ) (σ ν a b : ℝ) (n : ℤ) :=
  response (K c σ ν n) (start ν a b)

def rateResponse (c : ℝ × ℝ → ℝ) (σ ν a b : ℝ) (n : ℤ) :=
  response (W c σ ν n) (start ν a b)

structure TimeEstimates (d ν a b M : ℝ) (f y : ℝ → ℂ) : Prop where
  cont : Continuous y
  zero : y (start ν a b) = 0
  point : ∀ t ∈ Icc a b, ‖y t‖ ≤ M * timeMass a b f
  uniform : ∀ H : ℝ, (∀ s ∈ Icc a b, ‖f s‖ ≤ H) →
    ∀ t ∈ Icc a b, d*|ν| * ‖y t‖ ≤ M * H
  integral : d*|ν| * timeMass a b y ≤ M * timeMass a b f

theorem KernelBound.estimates {C : ℝ} {L : ℝ → ℝ → ℂ}
    (g : KernelBound d ν a b C L) (l : a ≤ b) (j : Continuous f) :
    TimeEstimates d ν a b C f (response L (start ν a b) f) :=
  ⟨response_cont g.cont j _,response_start ..,fun _ => g.point j,
    fun _ h _ => g.sup j h,g.mass l j⟩

theorem Rate.time_estimates (h : Rate c A B d) (k : ℕ) :
    ∃ M, Majorant k M ∧ ∀ {a b σ}, Clock A B a b σ → ∀ (ν : ℝ) (n : ℤ) {f : ℝ → ℂ},
    Continuous f →
      TimeEstimates d ν a b (M n) f (waveResponse c σ ν a b n f) ∧
      TimeEstimates d ν a b (M n) f (rateResponse c σ ν a b n f) := by
  obtain ⟨M,u,e⟩ := h.envelope k
  refine ⟨M,u,?_⟩
  intro a b σ g ν n f j
  exact ⟨(e g ν n).1.estimates g.le j,(e g ν n).2.estimates g.le j⟩

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.KernelBound.estimates
#print axioms MigrationGeometry.Carrier.Evolution.Rate.time_estimates
