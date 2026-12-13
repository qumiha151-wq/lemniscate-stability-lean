import Migration.FactorConvolution
import Migration.InitialMeanFourier

noncomputable section
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open GeometricRate ExactInitial.Packed
set_option backward.isDefEq.respectTransparency false

/-- Only the frequency set is deduplicated. Every occurrence in the
original table contributes to the coefficient at that frequency. -/
def signal_support (g : Table) (k : ℤ) : Finset ℤ :=
  ((g.rows k).map Prod.fst).toFinset

def wave_coeff (g : Table) (k : ℤ) (v : ℤ → ℤ → ℤ → ℂ) (n : ℤ) : ℂ :=
  ((g.rows k).map fun (j,r,i) => if j = n then v j r i else 0).sum

def signal_coeff (g : Table) (k : ℤ) : ℤ → ℂ :=
  wave_coeff g k fun _ r i => (r:ℂ) + (i:ℂ) * Complex.I

private theorem sum_rows (v : ℤ → ℤ → ℤ → ℂ) (s : Finset ℤ) (x : ℝ)
    (rows : List (ℤ × ℤ × ℤ)) (h : ∀ z ∈ rows, z.1 ∈ s) :
    (rows.map fun (j,r,i) => v j r i * carrier j x).sum =
      ∑ n ∈ s, (rows.map fun (j,r,i) => if j = n then v j r i else 0).sum *
        direction ((n:ℝ)*x) := by
  induction rows with
  | nil => simp
  | cons z rows ih =>
    obtain ⟨j,r,i⟩ := z
    have hj : j ∈ s := h (j,r,i) (List.mem_cons_self ..)
    have e : carrier j x = direction ((j:ℝ)*x) := by
      simp only [carrier,direction,Complex.ofReal_mul,Complex.ofReal_intCast,mul_assoc]
    rw [List.map_cons,List.sum_cons,ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    simp only [List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib]
    simp [ite_mul,hj,e]

theorem wave_factor (g : Table) (k : ℤ) (v : ℤ → ℤ → ℤ → ℂ) :
    g.wave v k = factor (signal_support g k) (wave_coeff g k v) := by
  funext x
  apply sum_rows v (signal_support g k) x (g.rows k)
  intro z hz
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨z,hz,rfl⟩)

theorem signal_factor (g : Table) (k : ℤ) :
    g.signal k = factor (signal_support g k) (signal_coeff g k) :=
  wave_factor g k _

theorem dsignal_factor (g : Table) (k : ℤ) :
    g.dsignal k = factor (signal_support g k)
      (fun n => (n:ℂ) * Complex.I * signal_coeff g k n) := by
  funext x
  have h := Table.signal_deriv k g x
  rw [signal_factor] at h
  exact h.unique (factor_deriv _ _ x)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.wave_factor
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.signal_factor
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.dsignal_factor
