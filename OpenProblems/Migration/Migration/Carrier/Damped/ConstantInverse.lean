import Migration.Carrier.Damped.ClassicalResponse

/-! # The fourth-order inverse on the physical cylinder with a sharp principal estimate -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Damped

section
open Evolution Frequency LongPeriod CellFourier Wiener Reconstruction Comparison
variable {a b d L ξ t r H M K : ℝ} {N m : ℤ} {i j k : ℕ}
variable {p q : ℤ → Paths a b} {f g u v : Wiener.Field a b}

variable (l : a ≤ b) (n : 0 < N) (hd : 0 < d) (uL : 0 < L)
  (s : OrderSum (LongPeriod.weight N) j p) (z : Cap N j f M)

def solve (l : a ≤ b) (N : ℤ) (d L : ℝ) (f : Wiener.Field a b) :=
  view N (paths l N d L (coefficients N f))

def Vanishes (l : a ≤ b) (u : Wiener.Field a b) :=
  ∀ x, u (⟨a,left_mem_Icc.mpr l⟩,x) = 0

def Classical (k : ℕ) (u : Wiener.Field a b) := ∀ τ, ContDiff ℝ k (Terminal.slice u τ)

def weighted (L : ℝ) (u : Wiener.Field a b) := ((L^4:ℝ):ℂ) • u

structure Solves (l : a ≤ b) (d L : ℝ) (c f u : Wiener.Field a b) : Prop where
  regular : Classical 4 u
  initial : Vanishes l u
  equation : Time l u ((d:ℂ) • (f - weighted L u - c * jet 4 u))

theorem zero_at_start (N : ℤ) (d L : ℝ) (f : Wiener.Field a b) :
    Vanishes l (solve l N d L f) := by
  intro x
  unfold solve view value
  simp only [paths,response_zero,zero_mul,tsum_zero]

include n hd uL z
theorem solve_sub (w : Cap N j g K) :
    solve l N d L (f-g) = solve l N d L f - solve l N d L g := by
  unfold solve
  rw [coefficients_sub n z w,paths_sub,
    view_sub (paths_sum l hd uL (summed n z).1) (paths_sum l hd uL (summed n w).1)]

theorem solve_jet (k : i ≤ 4) :
    jet i (solve l N d L f) = view N (scalarTerm N i (paths l N d L (coefficients N f))) :=
  closed_jet (fun _ h => (summed_gain l hd uL (summed n z).1 h).1) k

theorem solve_gain (k : i ≤ 4) : Cap N j (jet i (solve l N d L f)) (gain L i * M) := by
  rw [solve_jet l n hd uL z k]
  obtain ⟨s,v⟩ := summed n z
  obtain ⟨t,u⟩ := summed_gain l hd uL s k
  exact ⟨_,t,rfl,u.trans (mul_le_mul_of_nonneg_left v (by unfold gain; positivity))⟩

end

/-! ## Classical regularity up to the endpoint and the exact initial-boundary problem -/

section
open Evolution Frequency LongPeriod CellFourier Wiener Reconstruction Comparison
variable {a b d L ξ t r H M K : ℝ} {N m : ℤ} {i j k : ℕ}
variable {p q : ℤ → Paths a b} {f g u v : Wiener.Field a b}

variable (l : a ≤ b) (n : 0 < N) (hd : 0 < d) (uL : 0 < L)
  (s : OrderSum (LongPeriod.weight N) j p) (z : Cap N j f M)

include n hd uL z

theorem solve_classical : Classical 4 (solve l N d L f) := by
  intro τ
  refine contDiff_nat_iff_iteratedDeriv.mpr ⟨?_,?_⟩
  · intro i k
    exact Terminal.slice_cont (solve_gain l n hd uL z k) τ
  intro i k
  change Differentiable ℝ (Terminal.slice (jet i (solve l N d L f)) τ)
  rw [solve_jet l n hd uL z k.le,Terminal.slice_eq]
  have s := (summed n z).1
  exact fun x => (signal_space _ x (summed_gain l hd uL s k.le).1
    (summed_gain l hd uL s k).1 τ).differentiableAt

theorem solve_exact : Solves l d L 1 f (solve l N d L f) := by
  refine ⟨solve_classical l n hd uL z,zero_at_start l _ _ _ _,?_⟩
  have t := equation_time l hd uL (summed n z).1
  dsimp only at t
  rw [represent n z] at t
  rw [one_mul]
  exact t

theorem fourth_sharp : Cap N j (jet 4 (solve l N d L f)) M := by
  simpa [gain] using solve_gain l n hd uL z (i:=4) le_rfl

omit n hd uL z

theorem lower_gain (h : 1 ≤ L) (k : i ≤ 3) : gain L i ≤ L⁻¹ := by
  have m : L ≤ L^(4-i) := by
    simpa only [pow_one] using pow_le_pow_right₀ h (show 1 ≤ 4-i by omega)
  exact inv_anti₀ (zero_lt_one.trans_le h) m

theorem gain_nn (u : 0 < L) (i : ℕ) : 0 ≤ gain L i := by unfold gain; positivity

end

end Damped

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Damped.solve_sub
#print axioms MigrationGeometry.Carrier.Damped.solve_gain
#print axioms MigrationGeometry.Carrier.Damped.solve_classical
#print axioms MigrationGeometry.Carrier.Damped.solve_exact
#print axioms MigrationGeometry.Carrier.Damped.fourth_sharp
#print axioms MigrationGeometry.Carrier.Damped.lower_gain
