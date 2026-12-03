import SolitonClassification.RadialTurnReflection
import SolitonClassification.GlobalSupportFlow

/-! Whole-line physical similarity flow for unrestricted real dilation and
rotation. The polynomial growth estimates also realize the sharp test data. -/
noncomputable section
namespace ClosedSimilarity.PhysicalFlow
open Set Filter Metric
open scoped Topology NNReal
open GlobalSupport (Phase clipped clipped_norm clipped_lip clipped_eq weight weight_lip
  weight_mem weight_zero weight_one positionSize stressSize coordinate_bounds position_pos stress_pos rate_bound)
open SolitonClassification.Rotating (exists_unique_global_bounded_flow interval_solutions_agree)
open RadialTurns (field)
set_option backward.isDefEq.respectTransparency false

private theorem field_smooth (a b : ℝ) : ContDiff ℝ 1 (field a b) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [field] <;> fun_prop

private theorem scaled_extension (a b R : ℝ) (hR : 0 ≤ R) :
    ∃ (g : Phase → Phase) (K M : ℝ≥0),
      LipschitzWith K g ∧ (∀ x, ‖g x‖ ≤ M) ∧
      ∀ x, g x = weight R x • field a b x := by
  let S := R+1
  have hS : 0 ≤ S := by dsimp [S]; linarith
  let ball := closedBall (0 : Phase) S
  have hm (x : Phase) : clipped S x ∈ ball := by
    simpa only [ball, mem_closedBall_iff_norm, sub_zero] using clipped_norm hS x
  obtain ⟨K,hK⟩ := (field_smooth a b).contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0 : Phase) S) (isCompact_closedBall (0 : Phase) S)
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Phase) S).exists_bound_of_continuousOn
    (field_smooth a b).continuous.continuousOn
  let B : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  let F := fun x => field a b (clipped S x)
  have hF (x : Phase) : ‖F x‖ ≤ B := (hM _ (hm x)).trans (le_max_left _ _)
  have hL (x y : Phase) : ‖F x-F y‖ ≤ K*‖x-y‖ := by
    have h := lipschitzOnWith_iff_norm_sub_le.mp hK (hm x) (hm y)
    have hc := lipschitzWith_iff_norm_sub_le.mp (clipped_lip S) x y
    simp only [NNReal.coe_one,one_mul] at hc
    exact h.trans (mul_le_mul_of_nonneg_left hc K.coe_nonneg)
  refine ⟨fun x => weight R x • F x,K+B,B,?_,?_,?_⟩
  · rw [lipschitzWith_iff_norm_sub_le]
    intro x y
    have hw := lipschitzWith_iff_norm_sub_le.mp (weight_lip R) x y
    simp only [NNReal.coe_one,one_mul] at hw
    calc
      ‖weight R x • F x - weight R y • F y‖ =
          ‖weight R x • (F x-F y) + (weight R x-weight R y) • F y‖ := by
            rw [smul_sub,sub_smul]; abel_nf
      _ ≤ ‖weight R x • (F x-F y)‖ + ‖(weight R x-weight R y) • F y‖ := norm_add_le _ _
      _ ≤ 1*(K*‖x-y‖) + ‖x-y‖*B := by
          rw [norm_smul,norm_smul]
          exact add_le_add
            (mul_le_mul (by simpa [Real.norm_eq_abs, abs_of_nonneg (weight_mem R x).1] using
              (weight_mem R x).2) (hL x y) (norm_nonneg _) zero_le_one)
            (mul_le_mul hw (hF y) (norm_nonneg _) (norm_nonneg _))
      _ = ↑(K+B)*‖x-y‖ := by push_cast; ring
  · intro x
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (weight_mem R x).1]
    exact (mul_le_mul_of_nonneg_right (weight_mem R x).2 (norm_nonneg _)).trans
      (by simpa using hF x)
  · intro x
    by_cases h : ‖x‖ ≤ S
    · simp only [F,clipped_eq h]
    · have hz : weight R x = 0 := weight_zero (le_of_not_ge h)
      simp [hz]


private theorem size_rates {f : ℝ → Phase} {t a b μ : ℝ}
    (hf : HasDerivAt f (μ • field a b (f t)) t) :
    HasDerivAt (fun s => positionSize (f s)) (μ*(f t 3)/positionSize (f t)) t ∧
    HasDerivAt (fun s => stressSize (f s)) (-(μ*((a*f t 2+b*f t 3))*(f t 1))/stressSize (f t)) t := by
  have dh := hasDerivAt_pi.mp hf
  have dk : HasDerivAt (fun s => f s 0) (μ*(f t 1)) t := dh 0
  have dv : HasDerivAt (fun s => f s 1) (μ*(-(f t 0)^3/2-a*f t 2-b*f t 3)) t := dh 1
  have dp : HasDerivAt (fun s => f s 2) (μ*(-f t 0*f t 3)) t := dh 2
  have dq : HasDerivAt (fun s => f s 3) (μ*(1+f t 0*f t 2)) t := dh 3
  have hp : HasDerivAt (fun s => 1+(f s 2)^2+(f s 3)^2) (2*μ*f t 3) t := by
    convert! (((dp.pow 2).const_add 1).add (dq.pow 2)) using 1
    ring
  have hs : HasDerivAt (fun s => 1+((f s 0)^2/2)^2+(f s 1)^2) (-2*μ*((a*f t 2+b*f t 3))*(f t 1)) t := by
    convert! (((((dk.pow 2).div_const 2).pow 2).const_add 1).add (dv.pow 2)) using 1
    simp only [Pi.pow_apply]
    ring
  constructor
  · convert! hp.sqrt (by positivity) using 1
    change _ = _/(2*positionSize _)
    field_simp [(position_pos _).ne']
  · convert! hs.sqrt (by positivity) using 1
    change _ = _/(2*stressSize _)
    field_simp [(stress_pos _).ne']


def radius (a b T : ℝ) (x : Phase) :=
  let P:=positionSize x+T
  2*(stressSize x+(|a|+|b|)*P*T)+1+P

private theorem radius_pos (a b : ℝ) {T : ℝ} (hT : 0≤T) (x : Phase) : 0<radius a b T x := by
  unfold radius
  have hp:=position_pos x
  have hs:=stress_pos x
  positivity

theorem confinement {f : ℝ → Phase} {μ : ℝ → ℝ} {a b T : ℝ} (hT : 0 ≤ T)
    (hm : ∀ t, |μ t| ≤ 1) (hf : ∀ t, HasDerivAt f (μ t • field a b (f t)) t)
    {t : ℝ} (ht : |t| ≤ T) : ‖f t‖ ≤ radius a b T (f 0) := by
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith,hT⟩
  have dp (s : ℝ) := (size_rates (hf s)).1
  have ds (s : ℝ) := (size_rates (hf s)).2
  let P := positionSize (f 0)+T
  have hP : 0 ≤ P := add_nonneg (position_pos _).le hT
  have hb (s : ℝ) (h : s ∈ Icc (-T) T) : positionSize (f s) ≤ P := by
    have hbound (u : ℝ) (_ : u ∈ Icc (-T) T) :
        ‖deriv (fun v => positionSize (f v)) u‖ ≤ 1 := by
      rw [(dp u).deriv, Real.norm_eq_abs]
      simpa only [mul_one,abs_one] using rate_bound (b:=1) (hm u) (coordinate_bounds _).2.1 (position_pos _)
    have est := Convex.norm_image_sub_le_of_norm_deriv_le (fun u _ => (dp u).differentiableAt)
      hbound (convex_Icc (-T) T) h0 h
    simp only [Real.norm_eq_abs,sub_zero] at est
    exact (sub_le_iff_le_add.mp ((le_abs_self _).trans est)).trans
      (by dsimp [P]; linarith [abs_le.mpr h])
  have hbound (u : ℝ) (h : u ∈ Icc (-T) T) :
      ‖deriv (fun v => stressSize (f v)) u‖ ≤ (|a|+|b|)*P := by
    rw [(ds u).deriv,Real.norm_eq_abs,neg_div,abs_neg]
    exact (rate_bound (hm u) (coordinate_bounds _).2.2.1 (stress_pos _)).trans
      (by
      calc
        |a*f u 2+b*f u 3| ≤ |a*f u 2|+|b*f u 3| := abs_add_le _ _
        _ ≤ |a| *P+|b| *P := by
          rw [abs_mul,abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left ((coordinate_bounds _).1.trans (hb u h)) (abs_nonneg a))
            (mul_le_mul_of_nonneg_left ((coordinate_bounds _).2.1.trans (hb u h)) (abs_nonneg b))
        _ = (|a|+|b|)*P := by ring)
  have ht' : t ∈ Icc (-T) T := abs_le.mp ht
  have est := Convex.norm_image_sub_le_of_norm_deriv_le (fun u _ => (ds u).differentiableAt)
    hbound (convex_Icc (-T) T) h0 ht'
  simp only [Real.norm_eq_abs,sub_zero] at est
  have hs : stressSize (f t) ≤ stressSize (f 0)+(|a|+|b|)*P*T := by
    linarith [le_abs_self (stressSize (f t)-stressSize (f 0)),mul_le_mul_of_nonneg_left ht (mul_nonneg (add_nonneg (abs_nonneg a) (abs_nonneg b)) hP)]
  have hp := hb t ht'
  have hc := coordinate_bounds (f t)
  have hs0 := (stress_pos (f t)).le
  apply (pi_norm_le_iff_of_nonneg (radius_pos a b hT _).le).mpr
  intro i
  change |f t i| ≤ 2*(stressSize (f 0)+(|a|+|b|)*P*T)+1+P
  fin_cases i <;> dsimp <;> linarith [hc.1,hc.2.1,hc.2.2.1,hc.2.2.2]


/-- An actual solution on every finite interval, with a radius independent of truncation. -/
theorem finite_solution (a b : ℝ) (x : Phase) (T : ℝ≥0) :
    ∃ f : ℝ → Phase, f 0 = x ∧ ∀ t : ℝ, |t| ≤ (T : ℝ) →
      ‖f t‖ ≤ radius a b T x ∧ HasDerivAt f (field a b (f t)) t := by
  let R := radius a b T x
  obtain ⟨g,K,M,hK,hM,hg⟩ := scaled_extension a b R (radius_pos a b T.coe_nonneg _).le
  obtain ⟨f,⟨h0,hf⟩,_⟩ := exists_unique_global_bounded_flow hK hM x
  have hd (t : ℝ) : HasDerivAt f (weight R (f t) • field a b (f t)) t := by
    rw [←hg]; exact hf t
  refine ⟨f,h0,fun t ht => ?_⟩
  have h := confinement T.coe_nonneg (fun u => by
    rw [abs_of_nonneg (weight_mem R (f u)).1]; exact (weight_mem R _).2) hd ht
  rw [h0] at h
  have hw : weight R (f t) = 1 := weight_one h
  exact ⟨h, by simpa only [hw,one_smul] using hd t⟩

lemma finite_agree {a b : ℝ} {x : Phase} {A B : ℝ≥0} (hA : 0 < (A : ℝ)) (hB : 0 < (B : ℝ))
    {f g : ℝ → Phase} (h0 : f 0 = g 0)
    (hf : ∀ t : ℝ, |t| ≤ (A : ℝ) → ‖f t‖ ≤ radius a b A x ∧ HasDerivAt f (field a b (f t)) t)
    (hg : ∀ t : ℝ, |t| ≤ (B : ℝ) → ‖g t‖ ≤ radius a b B x ∧ HasDerivAt g (field a b (g t)) t)
    {t : ℝ} (htA : |t| < A) (htB : |t| < B) : f t = g t := by
  let S := max (radius a b A x) (radius a b B x)
  obtain ⟨G,K,_,hK,_,hG⟩ := scaled_extension a b S
    ((radius_pos a b A.coe_nonneg x).le.trans (le_max_left _ _))
  apply interval_solutions_agree hK hA hB (f := f) (h := g) _ _ h0 htA htB
  · intro u hu
    obtain ⟨hbound,hd⟩ := hf u (abs_lt.mpr hu).le
    have hw : weight S (f u) = 1 := weight_one (hbound.trans (le_max_left _ _))
    simpa only [hG,hw,one_smul] using hd
  · intro u hu
    obtain ⟨hbound,hd⟩ := hg u (abs_lt.mpr hu).le
    have hw : weight S (g u) = 1 := weight_one (hbound.trans (le_max_right _ _))
    simpa only [hG,hw,one_smul] using hd

/-- Two-sided global existence and uniqueness for the unmodified polynomial field,
for every initial state and every pair of real similarity rates. -/
theorem exists_unique_solution (a b : ℝ) (x : Phase) :
    ∃! f : ℝ → Phase, f 0 = x ∧ ∀ t, HasDerivAt f (field a b (f t)) t := by
  choose f h0 hd using finite_solution a b x
  let A : ℝ → ℝ≥0 := fun t => ⟨|t|+1,by positivity⟩
  let φ := fun t => f (A t) t
  have hφ0 : φ 0 = x := h0 _
  have hφ (t : ℝ) : HasDerivAt φ (field a b (φ t)) t := by
    let B : ℝ≥0 := ⟨|t|+2,by positivity⟩
    have hB : 0 < (B : ℝ) := by change 0 < |t|+2; positivity
    have htB : |t| < (B : ℝ) := by change |t| < |t|+2; linarith
    have heq : φ =ᶠ[𝓝 t] f B := by
      have hn := (continuous_abs.tendsto t).eventually (eventually_lt_nhds htB)
      filter_upwards [hn] with u hu
      exact finite_agree (by change 0 < |u|+1; positivity) hB
        ((h0 _).trans (h0 _).symm) (hd (A u)) (hd B) (by change |u| < |u|+1; linarith) hu
    have H := ((hd B t htB.le).2).congr_of_eventuallyEq heq
    simpa only [heq.eq_of_nhds] using H
  refine ⟨φ,⟨hφ0,hφ⟩,?_⟩
  intro g hg
  have aux {y : ℝ → Phase} (hy0 : y 0 = x) (hy : ∀ t, HasDerivAt y (field a b (y t)) t)
      (B : ℝ≥0) (t : ℝ) (ht : |t| ≤ B) :
      ‖y t‖ ≤ radius a b B x ∧ HasDerivAt y (field a b (y t)) t := by
    refine ⟨?_,hy t⟩
    rw [←hy0]
    exact confinement (μ := fun _ => 1) B.coe_nonneg (by simp) (by simpa using hy) ht
  funext t
  have hA : 0 < (A t : ℝ) := by change 0 < |t|+1; positivity
  have htA : |t| < (A t : ℝ) := by change |t| < |t|+1; linarith
  exact finite_agree hA hA (hg.1.trans hφ0.symm) (aux hg.1 hg.2 _) (aux hφ0 hφ _) htA htA


/-- Period zero allows the full, possibly nonperiodic physical orbit. -/
theorem realizes (a b : ℝ) (z : Phase) :
    ∃u : PeriodicSupportProfile a b 0,RadialTurns.state u 0=z := by
  obtain ⟨f,⟨init,df⟩,_⟩:=exists_unique_solution a b z
  let u : PeriodicSupportProfile a b 0 := {
    k:=fun s=>f s 0, v:=fun s=>f s 1,p:=fun s=>f s 2,q:=fun s=>f s 3
    dk:=fun s=>hasDerivAt_pi.mp (df s) 0, dv:=fun s=>hasDerivAt_pi.mp (df s) 1
    dp:=fun s=>hasDerivAt_pi.mp (df s) 2, dq:=fun s=>hasDerivAt_pi.mp (df s) 3
    periodic_k:=fun s=>by simp, periodic_v:=fun s=>by simp
    periodic_p:=fun s=>by simp, periodic_q:=fun s=>by simp }
  refine ⟨u,?_⟩
  rw [← init]
  funext i
  fin_cases i <;> rfl

#print axioms realizes
end ClosedSimilarity.PhysicalFlow
