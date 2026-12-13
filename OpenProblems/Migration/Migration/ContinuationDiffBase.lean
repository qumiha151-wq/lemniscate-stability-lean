import Migration.ContinuationDiffPoint
import Migration.ContinuationDifference

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


def phaseEnergy (f : ℝ → ℝ) := jetEn 0 f + jetEn 2 f

def phaseBudget (B : ℝ) := 125*B^2 + 1024*B^6 + 16384*B^5

theorem phaseBudget_nonneg {B : ℝ} (hb : 0≤B) : 0 ≤ phaseBudget B := by
  unfold phaseBudget
  positivity

theorem phaseEnergy_nonneg (f : ℝ → ℝ) : 0 ≤ phaseEnergy f :=
  add_nonneg (jetEn_nonneg 0 f) (jetEn_nonneg 2 f)

theorem phaseEnergy_controls {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f)
    (per : Function.Periodic f period) : jetEn 1 f + jetEn 2 f ≤ 2*phaseEnergy f := by
  have c := jet_interpolation sm per 0
  have a : jetEn 1 f ≤ phaseEnergy f := by
    apply le_of_sq_le_sq _ (phaseEnergy_nonneg f)
    unfold phaseEnergy
    norm_num only [Nat.reduceAdd] at c
    nlinarith only [c,jetEn_nonneg 0 f,jetEn_nonneg 2 f]
  unfold phaseEnergy at a ⊢
  linarith only [a,jetEn_nonneg 0 f]

theorem subtract_jet {f g : ℝ → ℝ} (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g)
    (j : ℕ) (x : ℝ) :
    iteratedDeriv j (f-g) x = iteratedDeriv j f x - iteratedDeriv j g x :=
  by
    induction j generalizing x with
    | zero => simp
    | succ j ih =>
      rw [iteratedDeriv_succ,show iteratedDeriv j (f-g) = iteratedDeriv j f - iteratedDeriv j g
        from funext ih]
      exact ((diff_jet sf j x).sub (diff_jet sg j x)).deriv

variable {h k : ℝ} {θ ψ : ℝ → ℝ → ℝ}

theorem PhasePath.phaseEnergy_cont (p : PhasePath h θ) (q : PhasePath k ψ) :
    Continuous (fun t => phaseEnergy (θ t - ψ t)) := by
  have c (j : ℕ) : Continuous (fun t => jetEn j (θ t - ψ t)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume)
      (f:=fun t x => (iteratedDeriv j (θ t - ψ t) x)^2) _ 0 period
    apply ((p.joint j).sub (q.joint j) |>.pow 2).congr
    exact fun z => congrArg (· ^ 2) (subtract_jet (p.smooth z.1) (q.smooth z.1) j z.2).symm
  exact (c 0).add (c 2)

theorem energy_control {F : ℝ → ℝ} {C t : ℝ} (ht : 0 ≤ t) (c : Continuous F)
    (d : ∀ s ∈ Ioo 0 t, ∃ r, HasDerivAt F r s ∧ r ≤ C*F s) :
    F t ≤ Real.exp (C*t) * F 0 := by
  have g : Continuous (fun s => Real.exp (-(C*s))*F s) :=
    (continuous_const.mul continuous_id).neg.rexp.mul c
  have a : Real.exp (-(C*t))*F t ≤ Real.exp (-(C*0))*F 0 := by
    apply nonincrease ht g.continuousOn
    intro s hs
    obtain ⟨r,dr,bd⟩ := d s hs
    refine ⟨_,?_,(((hasDerivAt_id' s).const_mul C).neg.exp.mul dr)⟩
    simp only [Pi.neg_apply, mul_one]
    linarith only [mul_le_mul_of_nonneg_left bd (Real.exp_pos (-(C*s))).le]
  rw [mul_zero,neg_zero,Real.exp_zero,one_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at a
  exact a

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.PhasePath.phaseEnergy_cont
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.energy_control
