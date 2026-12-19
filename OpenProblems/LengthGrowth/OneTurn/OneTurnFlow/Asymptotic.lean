import OneTurnFlow.PowerLaw

/-! # Sharp length coefficient and decay from any qualifying time -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow LengthGrowth.ActualFlow.ForwardImmersion
open ClosedSimilarity ClosedSimilarity.Turning ClosedSimilarity.Turning.Physical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace OneTurnFlow


variable (c : ForwardImmersion) (hf : c.IsNormalFEF)
include hf

theorem winding (nonzero : arcTurn (c.position 0) 0 c.period ≠ 0)
    (initial : 2*c.normalizedProduct 0 ≤ 16*π^2) :
    (c.initialAbsoluteTurning=tau ∨ c.initialAbsoluteTurning=2*tau) ∧ c.HasDeficitGap := by
  let p := (c.regularPositionAt (le_refl 0)).closedFrenetCurve
  obtain ⟨n,z⟩ := Minimum.total_turn (asPlane p)
  rw [curvature_match] at z
  have h : arcTurn (c.position 0) 0 c.period=n*tau :=
    (c.nash_closed_turn_at hf (le_refl 0)).symm.trans z
  have q : c.initialAbsoluteTurning=|(n:ℝ)*tau| := congrArg abs h
  have u := pow_le_pow_left₀ (abs_nonneg _) (c.multicover_floor (le_refl 0)) 2
  rw [c.rootBending_sq (le_refl 0),q,sq_abs,mul_pow] at u
  have i : (n:ℝ)^2 ≤ 4 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos tp)
    unfold tau at u ⊢
    linarith only [u,initial]
  have y : -2 ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2 := by constructor <;> nlinarith only [i]
  have b : -2 ≤ n ∧ n ≤ 2 := by exact_mod_cast y
  have w : n ≠ 0 := by intro e;apply nonzero;rw [h,e];norm_num
  have turn : arcTurn (c.position 0) 0 c.period=2*π*n := by rw [h,tau,mul_comm]
  rcases show (n=1 ∨ n= -1) ∨ (n=2 ∨ n= -2) by omega with j|j
  · have r : (n:ℝ)=1 ∨ (n:ℝ)= -1 := by rcases j with rfl|rfl <;> norm_num
    exact ⟨Or.inl (absolute c r turn),gap c hf r turn initial⟩
  have n2 : (n:ℝ)^2=4 := by rcases j with rfl|rfl <;> norm_num
  have t2 : (2*π*n)^2=16*π^2 := by rw [mul_pow,n2];ring
  have a : c.initialAbsoluteTurning=2*tau := by
    rw [q,abs_mul,abs_of_pos tp]
    rcases j with rfl|rfl <;> norm_num
  refine ⟨Or.inr a,c.physical_deficit_gap hf (by rw [n2];norm_num) turn ?_⟩
  rw [t2]
  exact initial.trans (le_add_of_nonneg_right (NashConstants.allowance_pos _).le)

omit hf in
theorem quarter {x : ℝ} (h : 0 ≤ x) : (x^4)^((1:ℝ)/4)=x := by
  rw [←Real.rpow_natCast_mul h 4]
  norm_num

omit hf in
theorem ratio (a : ℝ) (an : 0 ≤ a)
    (lim : Tendsto (fun t => c.length t^4/t) atTop (𝓝 (2*a^4))) :
    Tendsto (fun t => c.length t/t^((1:ℝ)/4)) atTop (𝓝 ((2:ℝ)^((1:ℝ)/4)*a)) := by
  have j := lim.rpow_const (p:=((1:ℝ)/4)) (Or.inr (by norm_num))
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (pow_nonneg an 4),quarter an] at j
  refine j.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [Real.div_rpow (pow_nonneg (c.length_pos ht).le 4) ht,quarter (c.length_pos ht).le]

omit hf in
theorem shifted {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    (c.rescaled 1 s one_pos hs).normalizedProduct t=c.normalizedProduct (s+t) := by
  rw [normalizedProduct,normalizedProduct,rescaled_energy,rescaled_length]
  simp

/-- Both orientations and both possible nonzero winding magnitudes.
The energy restriction is imposed at a single nonnegative time. -/
theorem sharp (nonzero : arcTurn (c.position 0) 0 c.period ≠ 0)
    {s : ℝ} (hs : 0 ≤ s) (cap : 2*c.normalizedProduct s ≤ 16*π^2) :
    let a := c.initialAbsoluteTurning
    let T := c.length s^4/(4*tau^4)
    (a=tau ∨ a=2*tau) ∧
    AntitoneOn (fun t => 2*c.normalizedProduct t) (Ici s) ∧
    AntitoneOn (fun t => (2*c.normalizedProduct (s+t)-a^2)*
      (T+t)^((1:ℝ)/32000)) (Ici 0) ∧
    Tendsto (fun t => 2*c.normalizedProduct t) atTop (𝓝 (a^2)) ∧
    Tendsto (fun t => c.length t/t^((1:ℝ)/4)) atTop (𝓝 ((2:ℝ)^((1:ℝ)/4)*a)) := by
  let q := c.rescaled 1 s one_pos hs
  have qf : q.IsNormalFEF := c.rescaled_isNormalFEF hf _ _ _ _
  have qt : arcTurn (q.position 0) 0 q.period ≠ 0 := (c.offset_turn hf hs).trans_ne nonzero
  have qa : q.initialAbsoluteTurning=c.initialAbsoluteTurning := congrArg abs (c.offset_turn hf hs)
  have qi : 2*q.normalizedProduct 0 ≤ 16*π^2 := by
    rw [show q.normalizedProduct 0=c.normalizedProduct s from c.offset_product hs]
    exact cap
  obtain ⟨a,g⟩ := winding q qf qt qi
  have qt' : tau ≤ q.initialAbsoluteTurning := by rcases a with h|h <;> linarith only [h,tp]
  have qq : 6 ≤ q.initialAbsoluteTurning := by linarith only [qt',tl]
  have re (x : ℝ) : q.normalizedProduct x=c.normalizedProduct (s+x) := shifted c hs x
  have y := oscillation_limit q qf qt' g qi
  have l := q.sharp_length_of_oscillation_limit qf qq y
  rw [qa] at l a
  have qp : 0 ≤ c.initialAbsoluteTurning := by linarith only [qq,qa]
  refine ⟨a,?_,?_,?_,ratio c _ qp (c.offset_limit hs l)⟩
  · intro x hx z hz xz
    have k := q.deficit_product_antitone qf g (mem_Ici.mpr (sub_nonneg.mpr (mem_Ici.mp hx)))
      (mem_Ici.mpr (sub_nonneg.mpr (mem_Ici.mp hz)))
      (show x-s ≤ z-s by linarith only [xz])
    rw [re,re,show s+(x-s)=x by ring,show s+(z-s)=z by ring] at k
    exact mul_le_mul_of_nonneg_left k (by norm_num)
  · have m : startTime q=c.length s^4/(4*tau^4) := by
      unfold startTime q
      rw [rescaled_length];simp
    have k := quantitative q qf qt' g qi
    simpa only [multicoverOscillation,qa,re,m] using k
  · have r := y.comp (tendsto_atTop_add_const_right atTop (-s) (tendsto_id (α:=ℝ)))
    have x := r.add_const (c.initialAbsoluteTurning^2)
    rw [zero_add] at x
    simpa only [Function.comp_def,id_eq,multicoverOscillation,re,qa,
      show ∀ t : ℝ,s+(t+ -s)=t from fun t => by ring,sub_add_cancel] using x

end OneTurnFlow

#print axioms OneTurnFlow.winding
#print axioms OneTurnFlow.ratio
#print axioms OneTurnFlow.sharp
