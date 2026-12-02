import SolitonClassification.ComplexStressField
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Deriv.Pow

noncomputable section
open Set Filter Metric
open scoped Topology
namespace ClosedSimilarity.ComplexStress

def seriesValue (c : ℕ→ℂ) (z : ℂ) : ℂ := ∑' n, c n*z^n

theorem series_norm_summable {c : ℕ→ℂ} {M K : ℝ} (_mp : 0≤M) (kp : 0≤K)
    (bound : ∀n, ‖c n‖≤M*K^n) {z : ℂ} (hit : K*‖z‖<1) :
    Summable (fun n : ℕ=>‖c n*z^n‖) := by
  apply Summable.of_nonneg_of_le (fun n=>norm_nonneg _) (f:=fun n : ℕ=>M*(K*‖z‖)^n)
  · intro n
    rw [norm_mul,norm_pow,mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_right (bound n) (pow_nonneg (norm_nonneg z) n)]
  · exact (summable_geometric_of_lt_one (mul_nonneg kp (norm_nonneg z)) hit).mul_left M

theorem series_derivative {c : ℕ→ℂ} {M K : ℝ} (mp : 0<M) (kp : 0<K)
    (bound : ∀n, ‖c n‖≤M*K^n) {z : ℂ} (hit : ‖z‖<1/(2*K)) :
    HasDerivAt (seriesValue c) (∑' n : ℕ, (n+1:ℂ)*c (n+1)*z^n) z := by
  let disk:=ball (0:ℂ) (1/(2*K))
  let g:=fun (n : ℕ) (w : ℂ)=>c (n+1)*w^(n+1)
  let dg:=fun (n : ℕ) (w : ℂ)=>(n+1:ℂ)*c (n+1)*w^n
  let budget:=fun n : ℕ=>(M*K)*((n:ℝ)+1)*(1/2:ℝ)^n
  have bu : Summable budget := by
    have s1 := summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 1 (r:=1/2) (by norm_num)
    have s2 := summable_geometric_of_lt_one (show (0:ℝ)≤1/2 by norm_num) (by norm_num : (1/2:ℝ)<1)
    refine ((s1.add s2).mul_left (M*K)).congr (fun n=>?_ )
    simp [budget];ring
  have openD : IsOpen disk := isOpen_ball
  have inside (w : ℂ) (hw : w∈disk) : K*‖w‖<1/2 := by
    have h : ‖w‖<1/(2*K) := by simpa [disk,dist_zero_right] using hw
    have h' := (lt_div_iff₀ (show 0<2*K by positivity)).mp h
    linarith
  have dz (n : ℕ) (w : ℂ) (_ : w∈disk) : HasDerivAt (g n) (dg n w) w := by
    convert! ((hasDerivAt_pow (n+1) w).const_mul (c (n+1))) using 1
    dsimp [dg];push_cast;ring
  have db (n : ℕ) (w : ℂ) (hw : w∈disk) : ‖dg n w‖≤budget n := by
    have nn : ‖(n:ℂ)+1‖=(n:ℝ)+1 := by rw [←Nat.cast_succ,Complex.norm_natCast,Nat.cast_succ]
    dsimp only [dg,budget]
    rw [norm_mul,norm_mul,nn,norm_pow]
    calc
      _ ≤ ((n:ℝ)+1)*(M*K^(n+1))*‖w‖^n := by gcongr; exact bound _
      _ = (M*K)*((n:ℝ)+1)*(K*‖w‖)^n := by rw [mul_pow,pow_succ];ring
      _ ≤ _ := by gcongr;exact (inside w hw).le
  have pos : 0<1/(2*K) := by positivity
  have hz : z∈disk := by simpa [disk,dist_zero_right] using hit
  have has := hasDerivAt_tsum_of_isPreconnected bu openD (convex_ball _ _).isPreconnected dz db
    (show (0:ℂ)∈disk from mem_ball_self pos) (show Summable (fun n=>g n 0) by simp [g]) hz
  apply (has.const_add (c 0)).congr_of_eventuallyEq
  filter_upwards [openD.mem_nhds hz] with w hw
  have ss := (series_norm_summable mp.le kp.le bound (lt_trans (inside w hw) (by norm_num))).of_norm
  simpa [seriesValue,g] using ss.tsum_eq_zero_add

end ClosedSimilarity.ComplexStress
#print axioms ClosedSimilarity.ComplexStress.series_derivative
