import Migration.LocalWords

noncomputable section
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate
open GeometricRate
set_option backward.isDefEq.respectTransparency false

def waveIndex (z : Wave) : ℕ × ℤ := (z.1,z.2.1)

def gatheredCoeff (p : Series) (a : ℕ × ℤ) : ℂ :=
  (p.map fun z => if waveIndex z = a then z.2.2 else 0).sum

/-- Combine all occurrences before taking the absolute value of a coefficient. -/
def gather (p : Series) : Series :=
  (p.map waveIndex).dedup.map fun a => (a.1,a.2,gatheredCoeff p a)

/-- The spatial trace at zero keeps only the power of normalized time. -/
def traceS (p : Series) : Series :=
  gather (p.map fun z => (z.1,0,z.2.2))

private theorem grouped (p : Series) (s : Finset (ℕ × ℤ))
    (hs : ∀ z ∈ p, waveIndex z ∈ s) (y x : ℝ) :
    val p y x = ∑ a ∈ s, gatheredCoeff p a * (y:ℂ)^a.1 *
      direction ((a.2:ℝ)*x) := by
  induction p with
  | nil => simp [val_nil,gatheredCoeff]
  | cons z p ih =>
    have hz := hs z (List.mem_cons_self ..)
    rw [val_cons,ih (fun u hu => hs u (List.mem_cons_of_mem _ hu))]
    simp only [gatheredCoeff,List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib]
    simp [ite_mul,hz]
    rfl

theorem val_gather (p : Series) (y x : ℝ) :
    val (gather p) y x = val p y x := by
  rw [val,gather,List.map_map,← List.sum_toFinset _ (List.nodup_dedup _)]
  symm
  refine grouped p (p.map waveIndex).dedup.toFinset ?_ y x
  intro z hz
  exact List.mem_toFinset.mpr (List.mem_dedup.mpr (List.mem_map.mpr ⟨z,hz,rfl⟩))

theorem val_traceS (p : Series) (y x : ℝ) :
    val (traceS p) y x = val p y 0 := by
  rw [traceS,val_gather]
  simp [val,Function.comp_def]

theorem val_control (p : Series) {y : ℝ} (hy : |y| ≤ 1) (x : ℝ) :
    ‖val p y x‖ ≤ mass (gather p) := by
  simpa only [val_gather] using val_bound (gather p) hy x

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.val_gather
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.val_traceS
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.LocalRate.val_control
