import Migration.RestartDuhamelModes
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Shift

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.PhysicalModes

theorem periodic_deriv {f : ℝ→ℂ} (hp:Function.Periodic f period) :
    Function.Periodic (deriv f) period := by
  intro x
  rw [←deriv_comp_add_const (f:=f)]
  exact congrArg (fun g:ℝ→ℂ=>deriv g x) (funext hp)

theorem periodic_iterated {f : ℝ→ℂ} (hp:Function.Periodic f period) (k:ℕ) :
    Function.Periodic (iteratedDeriv k f) period := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hp
  | succ k ih => rw [iteratedDeriv_succ];exact periodic_deriv ih

theorem coeff_iterated_four {f : ℝ→ℂ} (hp:Function.Periodic f period)
    (hf:ContDiff ℝ 4 f) (n:ℤ) :
    coeff (iteratedDeriv 4 f) n=(n:ℂ)^4*coeff f n := by
  have edge (k:ℕ) : iteratedDeriv k f period=iteratedDeriv k f 0 := by
    simpa only [zero_add] using periodic_iterated hp k 0
  have step (k:ℕ) (hk:k<4) (s:ℝ) :
      HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k+1) f s) s := by
    rw [iteratedDeriv_succ]
    exact (hf.differentiable_iteratedDeriv k (by exact_mod_cast hk) s).hasDerivAt
  simpa only [iteratedDeriv_zero] using coeff_fourth n (edge 0) (edge 1) (edge 2) (edge 3)
    (step 0 (by decide)) (step 1 (by decide)) (step 2 (by decide)) (step 3 (by decide))
    (hf.continuous_iteratedDeriv 4 le_rfl)

/-- Project the pointwise native-time PDE to every weighted frequency.
The hypotheses concern the periodic spatial field and its time derivative;
there are no evolution hypotheses on the coefficients. -/
theorem project_pde {F N : ℝ→ℝ→ℂ} {I : Set ℝ} (hI:IsOpen I)
    (cF:ContinuousOn (fun z:ℝ×ℝ=>F z.1 z.2) (I ×ˢ Icc 0 period))
    (cN:ContinuousOn (fun z:ℝ×ℝ=>N z.1 z.2) (I ×ˢ Icc 0 period))
    (c4:ContinuousOn (fun z:ℝ×ℝ=>iteratedDeriv 4 (F z.1) z.2) (I ×ˢ Icc 0 period))
    (per:∀t∈I,Function.Periodic (F t) period) (smooth:∀t∈I,ContDiff ℝ 4 (F t))
    (cn:∀t∈I,Continuous (N t))
    (pde:∀t∈I,∀s∈Icc 0 period,HasDerivAt (fun r=>F r s)
      (N t s-iteratedDeriv 4 (F t) s) t)
    (n:ℤ) {t:ℝ} (ht:t∈I) :
    HasDerivAt (fun r=>(1+(n:ℝ)^2:ℝ) • coeff (F r) n)
      ((1+(n:ℝ)^2:ℝ) • coeff (N t) n -
        ((n:ℝ)^4:ℝ) • ((1+(n:ℝ)^2:ℝ) • coeff (F t) n)) t := by
  have d:=coeff_time (D:=fun t s=>N t s-iteratedDeriv 4 (F t) s) hI cF (cN.sub c4) pde n ht
  have e : (1+(n:ℝ)^2:ℝ) • coeff (fun s=>N t s-iteratedDeriv 4 (F t) s) n =
      (1+(n:ℝ)^2:ℝ) • coeff (N t) n - ((n:ℝ)^4:ℝ) • ((1+(n:ℝ)^2:ℝ) • coeff (F t) n) := by
    rw [coeff_sub (cn t ht) ((smooth t ht).continuous_iteratedDeriv 4 le_rfl),
      coeff_iterated_four (per t ht) (smooth t ht)]
    simp only [Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_intCast]
    ring
  exact (d.const_smul (1+(n:ℝ)^2:ℝ)).congr_deriv e

end MigrationGeometry.RestartDuhamel.PhysicalModes
#print axioms MigrationGeometry.RestartDuhamel.PhysicalModes.project_pde
