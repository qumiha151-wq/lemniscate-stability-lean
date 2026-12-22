import Migration.Carrier.Evolution.ExtendEvolution

/-! # The common solution operator on both time spaces and the integrated cell equation -/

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
namespace Rate
variable (h : Rate c A B d) (g : Clock A B a b σ)

def entry (ν : ℝ) (n : ℤ) : Data a b →L[ℂ] Paths a b :=
  solveTime g.le (h.K_cont σ ν n) (start ν a b)

def productEntry (ν : ℝ) (n : ℤ) : Data a b →L[ℂ] Paths a b :=
  solveTime g.le (h.W_cont σ ν n) (start ν a b)

theorem agreements (ν : ℝ) (n : ℤ) (f : Paths a b) (t : Icc a b) :
    h.entry g ν n (incl a b f) t = waveResponse c σ ν a b n (liftPath g.le f) t ∧
    h.productEntry g ν n (incl a b f) t = rateResponse c σ ν a b n (liftPath g.le f) t := by
  obtain ⟨_,_,w⟩ := h.envelope 0
  obtain ⟨u,v⟩ := w g ν n
  rw [entry,productEntry,u.solve_eq g.le,v.solve_eq g.le]
  exact ⟨rfl,rfl⟩

theorem entry_evolves (ν : ℝ) (n : ℤ) (x : Data a b) :
    Evolves (h.entry g ν n x) (((Pi.single 0 1 : ℤ → ℂ) n) • x -
      (ν:ℂ) • incl a b (h.productEntry g ν n x)) := by
  apply extend_equation
  intro f
  let y := liftPath g.le f
  let r := (Pi.single 0 1 : ℤ → ℂ) n
  let D := fun t => r * y t - (ν:ℂ) * rateResponse c σ ν a b n y t
  have j := liftPath_cont g.le f
  apply evolves_of_deriv (f := waveResponse c σ ν a b n y) (g := D)
    (fun t => (h.agreements g ν n f t).1)
  · intro t
    unfold D y
    rw [liftPath_eq,← (h.agreements g ν n f t).2]
    rfl
  · exact h.response_deriv σ ν n (start ν a b) j
  exact (continuous_const.mul j).sub (continuous_const.mul
    (response_cont (h.W_cont σ ν n) j _))

end Rate

end Evolution

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Evolution.Rate.agreements
#print axioms MigrationGeometry.Carrier.Evolution.Rate.entry_evolves
