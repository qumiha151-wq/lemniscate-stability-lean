import Migration.ContinuationRealData
import Migration.LaurentSliceEnergy

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge.Basin
open PhysicalModes AngleRecovery
set_option maxHeartbeats 620000
set_option backward.isDefEq.respectTransparency false

/-! A physical-space neighbourhood. The radius is measured by an integral,
without choosing a cutoff for the Fourier series. -/

def weight (n : ℤ) : ℝ := 1 / (1+(n:ℝ)^2)

theorem weight_sum : Summable weight := by
  let z := fun n : ℤ => if n=0 then (1:ℝ) else 0
  have sz : Summable z := by
    apply summable_of_hasFiniteSupport
    apply Set.Finite.subset (Set.finite_singleton (0:ℤ))
    intro n hn
    by_contra ne
    exact hn (by simp [z, show n≠0 from ne])
  have sq := (Real.summable_one_div_int_pow (p:=2)).mpr (by decide)
  apply Summable.of_nonneg_of_le (fun n => by unfold weight; positivity) _ (sz.add sq)
  intro n
  by_cases hn : n = 0
  · simp [hn,z,weight]
  have np : 0 < (n:ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast hn)
  change weight n ≤ z n + 1 / (n:ℝ)^2
  rw [show z n = 0 from if_neg hn, zero_add,weight]
  exact one_div_le_one_div_of_le np (by linarith)

def factor : ℝ := (∑' n, weight n) + 1

theorem factor_ge : 1 ≤ factor := by
  unfold factor
  have q : 0 ≤ ∑' n, weight n := tsum_nonneg fun _ => by unfold weight; positivity
  linarith

theorem mode_young (n x a : ℝ) :
    a*((1+n^2)*x) ≤ a^2*(1/(1+n^2)) + (x^2 + (|n|^3*x)^2) := by
  rw [mul_pow,←pow_mul,show (3:ℕ)*2=2*3 from rfl,pow_mul,sq_abs]
  have h : 0 < 4*(1+n^2) := by positivity
  apply le_of_mul_le_mul_left _ h
  field_simp
  nlinarith only [sq_nonneg (2*a-(1+n^2)^2*x),sq_nonneg ((1+n^2)*(1-n^2)*x)]

theorem coeff_norm {f : ℝ → ℂ} (pf : Function.Periodic f period) (sf : ContDiff ℝ ∞ f)
    (n : ℤ) (j : ℕ) (hj : j ≤ 3) : ‖coeff (iteratedDeriv j f) n‖ = |(n:ℝ)|^j * ‖coeff f n‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have sm : ContDiff ℝ 4 f := sf.of_le (by decide)
    have edge : iteratedDeriv j f period = iteratedDeriv j f 0 := by
      simpa only [zero_add] using periodic_iterated pf j 0
    have d (x : ℝ) : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j+1) f x) x := by
      rw [iteratedDeriv_succ]
      exact (sm.differentiable_iteratedDeriv j (by exact_mod_cast (show j<4 by omega)) x).hasDerivAt
    rw [coeff_space n edge d (sm.continuous_iteratedDeriv (j+1) (by exact_mod_cast (show j+1 ≤ 4 by omega))),
      norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_intCast,ih (by omega),pow_succ]
    ring

def size (f : ℝ → ℂ) := Laurent.circleEnergy f + Laurent.circleEnergy (iteratedDeriv 3 f)

theorem has_energy {f : ℝ → ℂ} (pf : Function.Periodic f period) (sf : ContDiff ℝ ∞ f) :
    HasSum (fun n : ℤ => ‖coeff f n‖^2 + (|(n:ℝ)|^3 * ‖coeff f n‖)^2) (size f) := by
  have c := sf.continuous_iteratedDeriv (m:=3) (by decide)
  have q := (Laurent.circle_parseval sf.continuous).add (Laurent.circle_parseval c)
  simp only [coeff_norm pf sf _ 3 le_rfl] at q
  exact q

end MigrationGeometry.RestartDuhamel.Charge.Basin
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.weight_sum
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.mode_young
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.coeff_norm
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.has_energy
