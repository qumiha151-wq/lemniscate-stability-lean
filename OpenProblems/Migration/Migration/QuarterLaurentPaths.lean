import Migration.QuarterHarmonicBound
import Migration.QuarterPrimitiveParts
import Migration.QuarterIntegerResidual

/-! Evaluate finite Laurent data as an actual path in the Wiener space.
The phase need only be continuous, including at Chebyshev endpoints. -/

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.Laurent
open _root_.MigrationGeometry.RestartDuhamel.Field PhysicalModes PrimitiveBounds
variable {h : ℝ}
set_option maxHeartbeats 900000

abbrev PathPhase (h : ℝ) := C(Icc (0:ℝ) h, ℝ)

def modePath (u : PathPhase h) (p : Series) (n : ℤ) : Path h where
  toFun t := coeff (value p (u t)) n
  continuous_toFun := by
    simp only [coeff_value,Finsupp.sum]
    apply continuous_finsetSum
    intro k _
    by_cases e : n=k.2
    · simp only [e,if_true,wave]
      fun_prop
    · simp only [e,if_false]
      exact continuous_const

theorem modePath_bound (u : PathPhase h) (p : Series) (n : ℤ) :
    ‖modePath u p n‖ ≤ peak p n := by
  have hn : 0 ≤ peak p n := (norm_nonneg _).trans (coeff_le_peak p 0 n)
  exact (ContinuousMap.norm_le _ hn).mpr fun _ => coeff_le_peak .. 

def path (u : PathPhase h) (p : Series) : Spectrum h := by
  refine ⟨modePath u p,memℓp_gen ?_⟩
  simp only [ENNReal.toReal_one,Real.rpow_one]
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (modePath_bound u p)
    (peak_hasSum p).summable

theorem path_value (u : PathPhase h) (p : Series) (t : Icc (0:ℝ) h) :
    field (path u p) t = value p (u t) :=
  (field_of_coeff _ _ _ (value_cont ..) (value_periodic p (u t)) (fun _ => rfl)).symm

theorem path_dx (u : PathPhase h) (p : Series) :
    Diff (path u p) (path u (dx p)) := by
  intro t s
  rw [path_value,path_value]
  exact value_dx .. 

theorem path_prod (u : PathPhase h) (p q : Series) :
    path u (convolve p q) = product (path u p) (path u q) := by
  apply ext_field
  intro t s
  rw [field_product,path_value,path_value,path_value,value_convolve]

theorem path_sub (u : PathPhase h) (p q : Series) :
    path u (p-q) = path u p-path u q := by
  apply ext_field
  intro t s
  rw [field_sub,path_value,path_value,path_value,value_sub]

theorem path_mass (u : PathPhase h) (p : Series) :
    ‖path u p‖ ≤ mass p := by
  rw [←abs_total,←(peak_hasSum p).tsum_eq]
  exact (abs_summable _).tsum_le_tsum (modePath_bound u p) (peak_hasSum p).summable

theorem path_flat (u : PathPhase h) {p : Series} {B : ℝ} (cap : ∀ n, peak p n ≤ B) :
    Flat (path u p) B := fun n => (modePath_bound u p n).trans (cap n)

def squareMass (p : Series) : ℝ := p.sum fun _ z => ‖z‖^2

def Static (p : Series) : Prop := ∀ k ∈ p.support, k.1 = 0

theorem path_energy (u : PathPhase h) {p : Series} (st : Static p) :
    Energy (path u p) (squareMass p) := by
  have sum : HasSum (fun n => p.sum fun k z => if n=k.2 then ‖z‖^2 else 0) (squareMass p) :=
    hasSum_sum (s:=p.support) (f:=fun k n => if n=k.2 then ‖p k‖^2 else 0)
      (a:=fun k => ‖p k‖^2) fun _ _ => hasSum_ite_eq _ _
  unfold Energy
  rw [←sum.tsum_eq]
  apply (square_summable _).tsum_le_tsum _ sum.summable
  intro n
  apply (pow_le_pow_left₀ (norm_nonneg _) (modePath_bound u p n) 2).trans_eq
  unfold peak Finsupp.sum
  rw [Finset.sum_eq_single (0,n),Finset.sum_eq_single (0,n)]
  · simp
  all_goals
    first
    | intro h
      simp [Finsupp.notMem_support_iff.mp h]
    | intro k hk ne
      have e : n ≠ k.2 := fun b => ne (Prod.ext (st k hk) b.symm)
      simp [e]

end MigrationGeometry.RestartDuhamel.Laurent
#print axioms MigrationGeometry.RestartDuhamel.Laurent.path_mass
#print axioms MigrationGeometry.RestartDuhamel.Laurent.path_energy
