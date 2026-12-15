import Migration.SlopeFare
import Migration.SlopeWindow

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {P : ℕ → Panel} {k : ℕ → ℝ} {u : ℕ → ℝ → ℝ → ℝ}
  {i j : ℕ} {a s l b : ℝ}

theorem Plan.partial_account (p : Plan P k) (hj : j ≤ 453)
    (hl : 0 ≤ l) (hb : b ≤ (P j).S) (lb : l ≤ b)
    {T : ℝ} (start : T ≤ (P j).t l) (i : ℕ) :
    let D := P j
    let r := k i
    ∃ B : ℝ → ℝ, ContinuousOn B (Icc l b) ∧
      (∀ v ∈ Ioo l b, DifferentiableAt ℝ B v) ∧
      (∀ v ∈ Ioo l b, 16*r^2*amplitude P k i j v +
        creditRate r (D.t v-T) (D.ρ v^4)/10^6 ≤ deriv B v) ∧
      B b-B l ≤ 16*r^2*fare P k i j + (credit r (D.t b-T)-credit r (D.t l-T))/10^6 := by
  let D := P j
  let r := k i
  have c := p.clocks j hj
  have sub : Icc l b ⊆ Icc (0:ℝ) D.S := Icc_subset_Icc hl hb
  have ins : Ioo l b ⊆ Ioo (0:ℝ) D.S := Ioo_subset_Ioo hl hb
  have l0 := sub (left_mem_Icc.mpr lb)
  have b0 := sub (right_mem_Icc.mpr lb)
  have time (v : ℝ) (hv : v ∈ Icc l b) : 0 ≤ D.t v-T :=
    sub_nonneg.mpr (start.trans ((D.monotone c).monotoneOn l0 (sub hv) hv.1))
  obtain ⟨L,cl,dl,cap,inc,tot⟩ := amplitude_path P k i j
  have delta : L b-L l ≤ fare P k i j :=
    (sub_le_sub (inc b0 D.final_mem hb) (inc D.start l0 hl)).trans tot
  let B := fun v => 16*r^2*L v + credit r (D.t v-T)/10^6
  have der (v : ℝ) (hv : v ∈ Ioo l b) :
      HasDerivAt B (16*r^2*deriv L v + creditRate r (D.t v-T) (D.ρ v^4)/10^6) v := by
    have tv : 0 < D.t v-T := sub_pos.mpr (start.trans_lt
      (D.monotone c l0 (sub (Ioo_subset_Icc_self hv)) hv.1))
    exact ((dl v (ins hv)).hasDerivAt.const_mul (16*r^2)).add
      ((credit_rate r ((c v (ins hv)).sub_const T) tv).div_const (10^6))
  refine ⟨B,?_,fun v hv => (der v hv).differentiableAt,?_,?_⟩
  · have cc : ContinuousOn (fun v => credit r (D.t v-T)) (Icc l b) :=
      fun v hv => ((credit_cont r (time v hv)).comp (f:=fun w => D.t w-T) (x:=v)
        (show ContinuousAt (fun w => D.t w-T) v from
          D.st.continuous.continuousAt.sub continuousAt_const)).continuousWithinAt
    exact (continuousOn_const.mul (cl.mono sub)).add (cc.div_const _)
  · intro v hv
    rw [(der v hv).deriv]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (cap v (ins hv)) (by positivity)) _
  · dsimp only [B,D,r]
    linarith only [mul_le_mul_of_nonneg_left delta (show 0 ≤ 16*(k i)^2 by positivity)]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.partial_account
