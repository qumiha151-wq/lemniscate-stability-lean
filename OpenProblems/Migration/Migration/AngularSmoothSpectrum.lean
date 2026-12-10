import Migration.AngularMomentGain

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.Weighted
open _root_.MigrationGeometry.RestartDuhamel.Field
variable {h : ℝ}

def jet {x : Spectrum h} (j : ℕ) (hj : HasMoment j x) : Spectrum h := by
  let w := fun n : ℤ => (Complex.I*(n:ℂ))^j
  refine ⟨fun n => w n • x n,memℓp_gen ?_⟩
  simp only [ENNReal.toReal_one,Real.rpow_one]
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ hj
  intro n
  rw [norm_smul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simp only [w,norm_pow,norm_mul,Complex.norm_I,one_mul,Complex.norm_intCast]
  apply pow_le_pow_left₀ (abs_nonneg _)
  linarith

theorem field_jets {x : Spectrum h} (mom : ∀j,HasMoment j x) :
    (∀ t,ContDiff ℝ ∞ (field x t)) ∧
    ∀ j,Continuous (fun z : Icc (0:ℝ) h × ℝ => iteratedDeriv j (field x z.1) z.2) := by
  let Y := fun j => jet j (mom j)
  have start : Y 0=x := by
    apply Subtype.ext
    funext n
    change (Complex.I*(n:ℂ))^0 • x n=x n
    rw [pow_zero,one_smul]
  have d (j : ℕ) (t : Icc (0:ℝ) h) (s : ℝ) :
      HasDerivAt (field (Y j) t) (field (Y (j+1)) t s) s := by
    apply field_hasDerivAt
    intro n
    change (Complex.I*(n:ℂ))^(j+1)*x n t=Complex.I*(n:ℂ)*((Complex.I*(n:ℂ))^j*x n t)
    rw [pow_succ]
    ring
  have e (j : ℕ) (t : Icc (0:ℝ) h) : iteratedDeriv j (field x t)=field (Y j) t := by
    induction j with
    | zero => rw [iteratedDeriv_zero,start]
    | succ j ih => rw [iteratedDeriv_succ,ih]; exact funext (fun s => (d j t s).deriv)
  constructor
  · intro t
    apply contDiff_infty.mpr
    intro k
    have reg (l : ℕ) : ∀ j, ContDiff ℝ l (field (Y j) t) := by
      induction l with
      | zero => intro j; exact contDiff_zero.mpr ((field_joint_continuous (Y j)).comp (continuous_const.prodMk continuous_id))
      | succ l ih =>
        intro j
        rw [Nat.cast_succ]
        apply contDiff_succ_iff_deriv.mpr
        refine ⟨fun s => (d j t s).differentiableAt,by simp,?_⟩
        rw [show deriv (field (Y j) t)=field (Y (j+1)) t from funext (fun s => (d j t s).deriv)]
        exact ih (j+1)
    simpa only [start] using reg k 0
  · intro j
    simp only [e]
    exact field_joint_continuous _

end MigrationGeometry.RestartDuhamel.Weighted
#print axioms MigrationGeometry.RestartDuhamel.Weighted.field_jets
