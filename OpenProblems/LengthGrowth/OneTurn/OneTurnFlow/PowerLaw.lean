import OneTurnFlow.PhysicalGap

/-! # A scale-invariant decay estimate on the new sublevel -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning ClosedSimilarity.Turning.Physical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace OneTurnFlow


variable {T b : ℝ} {f g : ℝ → ℝ}

/-- A scalar logarithmic-time comparison. -/
theorem power_comparison (hp : 0 < T) (cf : ContinuousOn f (Ici 0))
    (df : ∀ s : ℝ,0 < s → HasDerivAt f (g s) s)
    (ineq : ∀ s : ℝ,0 < s → b*f s+(T+s)*g s ≤ 0) :
    AntitoneOn (fun s => f s*(T+s)^b) (Ici 0) := by
  have p {s : ℝ} (hs : 0 ≤ s) := add_pos_of_pos_of_nonneg hp hs
  have d (s : ℝ) (hs : 0 < s) : HasDerivAt (fun x => f x*(T+x)^b)
      (g s*(T+s)^b+f s*(b*(T+s)^(b-1))) s := by
    have w := ((hasDerivAt_id s).const_add T).rpow_const (p:=b) (Or.inl (p hs.le).ne')
    simpa only [Pi.mul_def,id_eq,mul_one,one_mul] using (df s hs).mul w
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact cf.mul ((continuousOn_const.add continuousOn_id).rpow_const (fun _ hs =>
      Or.inl (p hs).ne'))
  · rw [interior_Ici]
    exact fun s hs => (d s hs).differentiableAt.differentiableWithinAt
  rw [interior_Ici]
  intro s hs
  have h : 0 < s := hs
  have v : (T+s)^b=(T+s)^(b-1)*(T+s) := by
    simpa only [sub_add_cancel,Real.rpow_one] using (Real.rpow_add (p h.le) (b-1) 1)
  rw [(d s h).deriv,v]
  linarith only [mul_nonpos_of_nonpos_of_nonneg (ineq s h) (Real.rpow_nonneg (p h.le).le (b-1))]

variable (c : ForwardImmersion) (hf : c.IsNormalFEF)

/-- The initial length and the fixed turn determine the physical time
scale. No future-time quantity occurs in this offset. -/
def startTime (c : ForwardImmersion) := c.length 0^4/(4*tau^4)

theorem startTime_pos : 0 < startTime c :=
  div_pos (pow_pos (c.length_pos le_rfl) 4) (mul_pos (by norm_num) (pow_pos tp 4))

include hf

theorem linear_length (bound : ∀ s,0 ≤ s → 2*c.normalizedProduct s ≤ 16*π^2)
    {t : ℝ} (ht : 0 ≤ t) :
    c.length t^4 ≤ 64*tau^4*(startTime c+t) := by
  have u : 64*tau^4*startTime c=(2*c.length 0)^4 := by
    unfold startTime
    field_simp [tp.ne']
    ring
  rw [mul_add,u]
  rcases le_or_gt (c.length t) (2*c.length 0) with small|large
  · exact (pow_le_pow_left₀ (c.length_pos ht).le small 4).trans
      (le_add_of_nonneg_right (by positivity))
  obtain ⟨s,hs,h⟩ := intermediate_value_Icc ht (c.length_continuousOn.mono Icc_subset_Ici_self)
    (show c.length t/2∈Icc (c.length 0) (c.length t) from
      ⟨by linarith only [large],by linarith only [c.length_pos ht]⟩)
  have sec := c.secant_sq_le_energy_drop hf hs.1 hs.2
  rw [show c.length t-c.length s=c.length s by linarith only [h]] at sec
  have v : c.length s^2 ≤ t*c.energy s^2 := by
    linarith only [sec,mul_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg (c.energy t)),
      mul_nonneg hs.1 (sq_nonneg (c.energy s))]
  have y : c.normalizedProduct s ≤ 2*tau^2 := by
    unfold tau;linarith only [bound s hs.1]
  have w := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (c.normalizedProduct_nonneg s) y 2) ht
  unfold normalizedProduct at w
  have a : c.length s^4 ≤ t*(2*tau^2)^2 := by
    linarith only [mul_le_mul_of_nonneg_right v (sq_nonneg (c.length s)),w]
  rw [h] at a
  linarith only [a,show 0 ≤ (2*c.length 0)^4 by positivity]

variable {n : ℝ}

omit hf in
theorem absolute (hn : n=1 ∨ n= -1)
    (turn : arcTurn (c.position 0) 0 c.period=2*π*n) : c.initialAbsoluteTurning=tau := by
  have tr : c.initialAbsoluteTurning=|2*π*n| := congrArg abs turn
  rcases hn with rfl|rfl <;> simpa only [tau,mul_one,mul_neg_one,abs_neg,
    abs_of_pos (mul_pos two_pos pi_pos)] using tr

theorem quantitative (turn : tau ≤ c.initialAbsoluteTurning) (g : c.HasDeficitGap)
    (initial : 2*c.normalizedProduct 0 ≤ 16*π^2) :
    AntitoneOn (fun t => c.multicoverOscillation t*(startTime c+t)^((1:ℝ)/32000)) (Ici 0) := by
  let e (t : ℝ) := c.length t*c.dissipation t-c.energy t*c.lengthRate t
  have d (s : ℝ) (hs : 0 < s) : HasDerivAt c.multicoverOscillation (-2*e s) s := by
    apply (((c.normalizedProduct_hasDerivAt_normal hf hs).const_mul 2).sub_const
      (c.initialAbsoluteTurning^2)).congr_deriv
    dsimp [e];ring
  have co : ContinuousOn c.multicoverOscillation (Ici 0) :=
    (continuousOn_const.mul c.normalizedProduct_continuousOn).sub continuousOn_const
  apply power_comparison (startTime_pos c) co d
  intro s hs
  have key : tau^4/1000*c.multicoverOscillation s ≤ c.length s^4*e s :=
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ tp.le turn 4) (by norm_num : (0:ℝ) ≤ 1000))
      (c.oscillation_nonneg hs.le)).trans (g s hs)
  have ep : 0 ≤ e s := nonneg_of_mul_nonneg_right
    ((mul_nonneg (by positivity) (c.oscillation_nonneg hs.le)).trans key)
    (pow_pos (c.length_pos hs.le) 4)
  have bound (x : ℝ) (hx : 0 ≤ x) : 2*c.normalizedProduct x ≤ 16*π^2 :=
    (mul_le_mul_of_nonneg_left (c.deficit_product_antitone hf g self_mem_Ici hx hx)
      (by norm_num : (0:ℝ) ≤ 2)).trans initial
  have r := linear_length c hf bound hs.le
  apply le_of_mul_le_mul_left _ (pow_pos tp 4)
  linarith only [key,mul_le_mul_of_nonneg_right r ep]

theorem oscillation_limit (turn : tau ≤ c.initialAbsoluteTurning) (g : c.HasDeficitGap)
    (initial : 2*c.normalizedProduct 0 ≤ 16*π^2) :
    Tendsto c.multicoverOscillation atTop (𝓝 0) := by
  let K : ℝ := 1/32000
  let T := startTime c
  have hp : 0 < K := by dsimp [K];norm_num
  have tp : 0 < T := startTime_pos c
  have lim : Tendsto (fun t : ℝ => c.multicoverOscillation 0*T^K/(T+t)^K) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hp).comp (tendsto_const_nhds.add_atTop tendsto_id))
  apply squeeze_zero' _ _ lim
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact c.oscillation_nonneg ht
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  apply (le_div_iff₀ (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg tp ht) _)).mpr
  simpa only [add_zero] using quantitative c hf turn g initial self_mem_Ici ht ht

end OneTurnFlow

#print axioms OneTurnFlow.power_comparison
#print axioms OneTurnFlow.linear_length
#print axioms OneTurnFlow.quantitative
#print axioms OneTurnFlow.oscillation_limit
