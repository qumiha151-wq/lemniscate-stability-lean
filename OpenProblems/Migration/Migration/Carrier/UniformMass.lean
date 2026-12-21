import Migration.Carrier.ResidualBound

/-! # Pass cell moments to the uniform limit without a function-space completion -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
variable {a b c d x y f g : ℝ → ℝ} {s t : ℝ}


theorem mass_add (cf : Continuous f) (cg : Continuous g) :
    mass (fun s => f s + g s) ≤ 2 * (mass f + mass g) := by
  have a := mass_nn (fun s => 1*f s + -1*g s)
  rw [mass_mix cf cg] at a
  have b := mass_mix cf cg 1 1
  simp only [one_mul] at b
  linarith

theorem uniform_mass {U : ℕ → ℝ → ℝ} (c : Continuous f) (h : ∀ n, Continuous (U n))
    (e : TendstoUniformly U f atTop) :
    Tendsto (fun n => mass (fun s => f s - U n s)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε p
  have r := period_pos
  have z : 0 < ε/(2*π) := div_pos p r
  filter_upwards [Metric.tendstoUniformly_iff.mp e (√(ε/(2*π))/2)
    (by positivity)] with n d
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mass_nn _)]
  have a (s : ℝ) : |(f s-U n s)*(f s-U n s)| ≤ ε/(2*π)/4 := by
    rw [← sq,abs_of_nonneg (sq_nonneg _),← sq_abs]
    have v := d s
    rw [Real.dist_eq] at v
    apply (pow_le_pow_left₀ (abs_nonneg _) v.le 2).trans
    rw [div_pow,Real.sq_sqrt z.le]
    norm_num
  have j := (c.sub (h n)).mul (c.sub (h n))
  refine lt_of_le_of_lt ((le_abs_self _).trans ((prim_le j ⟨r.le,le_rfl⟩).trans
    (area_le_const j r.le (fun s _ => a s)))) ?_
  field_simp
  linarith

theorem moment_limit {U : ℕ → ℝ → ℝ} (c : Continuous f) (h : ∀ n, Continuous (U n))
    (e : TendstoUniformly U f atTop) (d : Continuous g) (u : ∀ n, moment g (U n) = 0) :
    moment g f = 0 := by
  have z := (tendsto_const_nhds (x := mass g)).mul (uniform_mass c h e)
  rw [mul_zero] at z
  suffices moment g f ^ 2 ≤ 0 by nlinarith
  apply ge_of_tendsto z
  apply Eventually.of_forall
  intro n
  have a := moment_sq d (c.sub (h n))
  have k := moment_mix d c (h n) 1 (-1)
  simp only [u n,one_mul,mul_zero,add_zero,neg_one_mul,← sub_eq_add_neg] at k
  rw [← k]
  exact a

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.uniform_mass
#print axioms MigrationGeometry.Carrier.moment_limit
