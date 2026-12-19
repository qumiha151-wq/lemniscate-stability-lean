import SolitonClassification.Limits.TwoRoots
import SolitonClassification.Limits.SupportLaw

/-! # Quantization of actual support periods in the circular limit -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Convergence
variable {p : ℕ → Profile} {Y W : ℝ → ℂ} {x : ℝ}
  (a : Convergence (fun n => (p n).slow) Y W)
include a

theorem circle_near {u : ℕ → ℝ} {L : ℝ}
    (e : Ellipse Y W) (h : ratio Y=1)
    (b : ∀ n, (p n).SupportLap (u n)) (l : Tendsto u atTop (𝓝 L)) :
    ∃ q : ℝ, q^2=3*γ ∧ Phased.Near (fun n => Phased.state (p n)) (Phased.circle q) := by
  obtain ⟨q,i,j⟩ := a.circle_state e h
  exact ⟨q,i,global_period_limit j (fun n => (b n).positive)
    (fun n => (p n).state_period (b n)) l⟩

theorem rate_infinite : Tendsto (fun n => (p n).slow.rate) atTop atTop :=
  a.fast.atTop_mul_const (by positivity : 0<(√2:ℝ)⁻¹) |>.congr fun _ => (div_eq_mul_inv _ _).symm

theorem period_from_counts {u : ℕ → ℝ} {L : ℝ}
    (e : Ellipse Y W) (h : ratio Y=1) (l : Tendsto u atTop (𝓝 L))
    {g : ∀ n, (p n).slow.Chart} {k : ℕ → ℕ}
    (m : ∀ n, (p n).Runs (g n) (u n) (k n)) :
    Tendsto (fun n => Phased.span (p n).slow.rate (k n)) atTop (𝓝 L) := by
  have i := (a.measured tendsto_const_nhds l
    (Eventually.of_forall fun n => (m n).lap.positive.le)).changes
  have r (x : ℝ) : radius W x=1 := by rw [radius,e.circle_weight h,Real.sqrt_one]
  have j : cycle/√2*frequency W 0 L=L := by
    simp only [frequency,r,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]
    have := cycle_pos
    field_simp
  have v := i.const_mul (cycle/√2)
  rw [j] at v
  exact v.congr fun n => (m n).phase_length.symm

theorem circle_period {u : ℕ → ℝ} {L : ℝ}
    (e : Ellipse Y W) (h : ratio Y=1) (l : Tendsto u atTop (𝓝 L))
    (b : ∀ n, (p n).SupportLap (u n))
    (g : ∀ n, (p n).slow.Chart) (j : ∀ n, ¬(p n).TwoRoots) :
    0<L ∧ ∃ k : ℕ, 1≤k ∧ omega0*L=k*π := by
  obtain ⟨q,i,v⟩ := a.circle_near e h b l
  choose k r using fun n => (p n).runs (b n) (g n)
  have w : Phased.Near (fun n => Phased.path (p n) (g n)) (Phased.circle q) :=
    fun δ d => (v δ d).mono fun n s t => s ((g n).time t)
  exact Phased.multiple_period a.rate_infinite i w (fun n => Profile.multiple (r n) (j n))
    (a.period_from_counts e h l r)

end Convergence

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Convergence.circle_period
