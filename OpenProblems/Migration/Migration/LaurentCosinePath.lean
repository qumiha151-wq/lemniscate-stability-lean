import Migration.LaurentInverseTime

noncomputable section
open Set MeasureTheory
namespace MigrationGeometry.RestartDuhamel.Laurent
open PhysicalModes
set_option maxHeartbeats 1000000

/-- The underlying path in the time variable ξ = cos u. -/
def CosinePath (p : Series) : Prop :=
  ∀ u, value p u = value p (Real.arccos (Real.cos u))

theorem CosinePath.clock {p : Series} (h : CosinePath p) : CosineClock p :=
  fun u => congrArg circleEnergy (h u)

theorem CosinePath.of_time {p : Series} (f : ℝ → ℝ → ℂ)
    (rep : ∀ u, value p u = f (Real.cos u)) : CosinePath p := by
  intro u
  rw [rep,rep,Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _)]

theorem value_by_fibers (σ : ℤ → ℂ) (p : Series) (u x : ℝ) :
    value (twist σ p) u x =
      ∑ n ∈ p.support.image Prod.snd, σ n * coeff (value p u) n * Field.wave n x := by
  rw [value_twist]
  unfold Finsupp.sum
  rw [←Finset.sum_fiberwise_of_maps_to (s:=p.support) (g:=Prod.snd)
    (t:=p.support.image Prod.snd) (fun _ h => Finset.mem_image_of_mem Prod.snd h)]
  apply Finset.sum_congr rfl
  intro n _
  rw [fiber_coeff,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  dsimp only
  rw [(Finset.mem_filter.mp hk).2]
  ring

namespace CosinePath
variable {p q : Series}

theorem symbol (a : CosinePath p) (σ : ℤ → ℂ) : CosinePath (twist σ p) := by
  intro u
  funext x
  rw [value_by_fibers,value_by_fibers,a u]

theorem prod (a : CosinePath p) (b : CosinePath q) : CosinePath (convolve p q) := by
  intro u
  funext x
  rw [value_convolve,value_convolve,a u,b u]

theorem sub (a : CosinePath p) (b : CosinePath q) : CosinePath (p-q) := by
  intro u
  funext x
  rw [value_sub,value_sub,a u,b u]

theorem add (a : CosinePath p) (b : CosinePath q) : CosinePath (p+q) := by
  intro u
  funext x
  rw [value_add,value_add,a u,b u]

end CosinePath

end MigrationGeometry.RestartDuhamel.Laurent
#print axioms MigrationGeometry.RestartDuhamel.Laurent.CosinePath.symbol
