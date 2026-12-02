import SolitonClassification.ComplexStressField
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
open Complex Filter Set Metric
open scoped Topology
set_option backward.isDefEq.respectTransparency false
namespace ClosedSimilarity.ComplexStress

/-- When curvature is bounded, the remaining system has linear growth in its
full state. No bound on the initial curvature derivatives is used here. -/
theorem linear_growth {a b : ℂ} {Y : State} {M : ℝ} (hk : ‖Y 0‖≤M) :
    ‖field a b Y‖≤(1+M)*‖Y‖+(M^3+‖a‖+‖b‖) := by
  have hM : 0≤M := (norm_nonneg _).trans hk
  have h1 := norm_le_pi_norm (f:=Y) (1 : Fin 4)
  have h2 := norm_le_pi_norm (f:=Y) (2 : Fin 4)
  have h3 := norm_le_pi_norm (f:=Y) (3 : Fin 4)
  have hpow : ‖Y 0‖^3≤M^3 := pow_le_pow_left₀ (norm_nonneg _) hk _
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i
  · change ‖Y 1‖≤_
    nlinarith [norm_nonneg a,norm_nonneg b,mul_nonneg hM (norm_nonneg Y),pow_nonneg hM 3]
  · change ‖Y 2-(Y 0)^3/2‖≤_
    apply (norm_sub_le _ _).trans
    rw [norm_div,norm_pow,show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
    nlinarith [norm_nonneg a,norm_nonneg b,mul_nonneg hM (norm_nonneg Y),pow_nonneg hM 3]
  · change ‖Y 0*Y 3-b‖≤_
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    have prod:=mul_le_mul hk h3 (norm_nonneg _) hM
    nlinarith [norm_nonneg a,norm_nonneg Y,pow_nonneg hM 3]
  · change ‖a-Y 0*Y 2‖≤_
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    have prod:=mul_le_mul hk h2 (norm_nonneg _) hM
    nlinarith [norm_nonneg b,norm_nonneg Y,pow_nonneg hM 3]

/-- Uniform bound along every radius of a holomorphic solution disk, valid
even when the available solution disk has smaller radius than the ambient cap. -/
theorem radial_state_bound {a b : ℂ} {Y : ℂ→State} {r R M : ℝ} (rR : r≤R)
    (eq : ∀z∈ball (0:ℂ) r,HasDerivAt Y (field a b (Y z)) z)
    (curv : ∀z∈ball (0:ℂ) r,‖Y z 0‖≤M) {w : ℂ} (hw : w∈ball (0:ℂ) r) :
    ‖Y w‖≤gronwallBound ‖Y 0‖ (R*(1+M)) (R*(M^3+‖a‖+‖b‖)) 1 := by
  have wr : ‖w‖<r := by simpa using hw
  have wR := wr.le.trans rR
  let Z:=fun t:ℝ=>Y ((t:ℂ)*w)
  let V:=fun t:ℝ=>w • field a b (Z t)
  have inside (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : (t:ℂ)*w∈ball (0:ℂ) r := by
    simp only [mem_ball,dist_zero_right,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans_lt wr
  have diff (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt Z (V t) t := by
    have step : HasDerivAt (fun z:ℂ=>Y (z*w)) (w • field a b (Z t)) (t:ℂ) := by
      simpa [Z,Function.comp_def] using (eq _ (inside t ht)).scomp (t:ℂ) ((hasDerivAt_id (t:ℂ)).mul_const w)
    simpa [Z,V,Function.comp_def] using step.scomp t (Complex.ofRealCLM.hasDerivAt (x:=t))
  have force (t : ℝ) (ht : t∈Ico (0:ℝ) 1) :
      ‖V t‖≤ R*(1+M)*‖Z t‖+R*(M^3+‖a‖+‖b‖) := by
    have hg:=linear_growth (a:=a) (b:=b) (curv _ (inside t ⟨ht.1,ht.2.le⟩))
    change ‖w • field a b (Z t)‖≤_
    rw [norm_smul]
    calc ‖w‖*‖field a b (Z t)‖≤R*((1+M)*‖Z t‖+(M^3+‖a‖+‖b‖)) :=
             mul_le_mul wR hg (norm_nonneg _) ((norm_nonneg w).trans wR)
         _ = _ := by ring
  have result:=norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t ht=>(diff t ht).continuousAt.continuousWithinAt)
    (fun t ht=>(diff t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt)
    (show ‖Z 0‖≤‖Y 0‖ by simp [Z]) force 1 (by constructor <;> norm_num)
  simpa [Z] using result

end ClosedSimilarity.ComplexStress

