import SolitonClassification.ComplexStressSeries
import SolitonClassification.ComplexStressQuadratic

noncomputable section
open Set Metric Filter
open scoped Topology
namespace ClosedSimilarity.ComplexStress

def trajectory {d} (W : Tensor d) (u : QState d) (z : ℂ) : QState d :=
  fun i=>seriesValue (fun n=>coeff W u n i) z

@[simp] theorem trajectory_zero {d} (W : Tensor d) (u : QState d) : trajectory W u 0=u := by
  funext i
  simp [trajectory,seriesValue,zero_pow_eq]

theorem trajectory_component_derivative {d} (W : Tensor d) (u : QState d) {M : ℝ} (mp : 0<M)
    (init : ∀i,‖u i‖≤M) {z : ℂ} (hit : ‖z‖<1/(2*(mass W*M))) (i : Fin d) :
    HasDerivAt (fun w=>trajectory W u w i) (bil W (trajectory W u z) (trajectory W u z) i) z := by
  let K:=mass W*M
  have kp : 0<K := mul_pos (mass_pos W) mp
  have bound (j : Fin d) (n : ℕ) : ‖coeff W u n j‖≤M*K^n := coeff_bound W u mp init n j
  have hz : K*‖z‖<1 := by
    have h := (lt_div_iff₀ (show 0<2*K by positivity)).mp hit
    linarith
  let f:=fun (j : Fin d) (n : ℕ)=>coeff W u n j*z^n
  have normsum (j : Fin d) : Summable (fun n=>‖f j n‖) := series_norm_summable mp.le kp.le (bound j) hz
  let conv:=fun (p : Fin d × Fin d) (n : ℕ)=> ∑ kl ∈ Finset.antidiagonal n, f p.1 kl.1*f p.2 kl.2
  have cp (p : Fin d × Fin d) : HasSum (conv p) (trajectory W u z p.1*trajectory W u z p.2) := by
    have h := (summable_norm_sum_mul_antidiagonal_of_summable_norm (normsum p.1) (normsum p.2)).of_norm.hasSum
    rw [←tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (normsum p.1) (normsum p.2)] at h
    exact h
  have lin (s : Finset (Fin d × Fin d)) : HasSum (fun n=> ∑p ∈ s,W p i*conv p n)
      (∑p ∈ s, W p i*(trajectory W u z p.1*trajectory W u z p.2)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      simpa only [Finset.sum_insert hp] using ((cp p).mul_left (W p i)).add ih
  have eqn (n : ℕ) : (n+1:ℂ)*coeff W u (n+1) i*z^n=∑p,W p i*conv p n := by
    rw [coeff_rule,Finset.sum_mul]
    simp only [bil,Finset.sum_mul,conv,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro ij hij
    have e:=Finset.mem_antidiagonal.mp hij
    dsimp [f]
    rw [←e,pow_add]
    ring
  have h:=series_derivative mp kp (bound i) hit
  apply h.congr_deriv
  simp_rw [eqn]
  rw [(lin Finset.univ).tsum_eq]
  simp [bil,mul_assoc]

end ClosedSimilarity.ComplexStress
#print axioms ClosedSimilarity.ComplexStress.trajectory_component_derivative
