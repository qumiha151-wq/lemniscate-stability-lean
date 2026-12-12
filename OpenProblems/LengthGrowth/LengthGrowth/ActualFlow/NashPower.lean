import LengthGrowth.ActualFlow.NashPhysicalGap
import LengthGrowth.ActualFlow.MulticoverSharpLength

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory LengthGrowth.NashConstants
namespace LengthGrowth.ActualFlow.ForwardImmersion
variable (c : ForwardImmersion)

/-- A physical slice inequality alone will suffice for the decay argument. -/
def HasDeficitGap : Prop :=
  ∀ s, 0<s → c.initialAbsoluteTurning^4/1000*c.multicoverOscillation s ≤
    c.length s^4*(c.length s*c.dissipation s-c.energy s*c.lengthRate s)

theorem physical_deficit_gap (hf : c.IsNormalFEF)
    {n : ℝ} (hn : 1 ≤ n^2)
    (turn : arcTurn (c.position 0) 0 c.period = 2*Real.pi*n)
    (initial : 2*c.normalizedProduct 0 ≤ (2*Real.pi*n)^2+allowance n) :
    c.HasDeficitGap := by
  intro s hs
  have tr : c.initialAbsoluteTurning=|2*Real.pi*n| := congrArg abs turn
  have c2 : c.initialAbsoluteTurning^2=(2*Real.pi*n)^2 := by rw [tr,sq_abs]
  have c4 : c.initialAbsoluteTurning^4=(2*Real.pi*n)^4 := by
    rw [show c.initialAbsoluteTurning^4=(c.initialAbsoluteTurning^2)^2 by ring,c2];ring
  have below:=(c.quarter_length_of_initial_deficit hf hn turn initial).1 s hs.le
  have floor (t : ℝ) (ht : 0≤t) : (2*Real.pi*n)^2 ≤ 2*c.normalizedProduct t := by
    have b:=pow_le_pow_left₀ (abs_nonneg _) (c.multicover_floor ht) 2
    rwa [c.rootBending_sq ht,c2] at b
  unfold multicoverOscillation
  rw [c4,c2]
  rcases lt_or_eq_of_le (floor s hs.le) with h|h
  · let g := c.regularPositionAt hs.le
    let p := g.closedFrenetCurve
    have e : p.energy=c.energy s := g.closedFrenetCurve_energy
    have d : p.dissipation=c.dissipation s := g.closedFrenetCurve_dissipation
    have l : p.period=c.length s := rfl
    have j : (∫ x in 0..p.period,p.curvature x*p.force x)=c.lengthRate s :=
      g.arclength_integral_curvature_force
    have u : 2*p.energy*p.period=2*c.normalizedProduct s := by
      rw [e,l,normalizedProduct]; ring
    have key := p.deficit_bending_gap hn ((c.nash_closed_turn_at hf hs.le).trans turn)
      (u ▸ h) (u ▸ below)
    rwa [u,d,j,l,e] at key
  · have hmin : IsLocalMin c.normalizedProduct s:=by
      filter_upwards [lt_mem_nhds hs] with x hx
      linarith only [h,floor x (le_of_lt hx)]
    have hd:=hmin.hasDerivAt_eq_zero (c.normalizedProduct_hasDerivAt_normal hf hs)
    rw [h,sub_self,mul_zero]
    exact mul_nonneg (by positivity) (by linarith only [hd])

theorem oscillation_nonneg {s:ℝ} (hs:0≤s) : 0≤c.multicoverOscillation s := by
  have b:=pow_le_pow_left₀ (abs_nonneg _) (c.multicover_floor hs) 2
  rwa [c.rootBending_sq hs,←sub_nonneg] at b

theorem deficit_product_antitone (hf : c.IsNormalFEF)
    (gap : c.HasDeficitGap) : AntitoneOn c.normalizedProduct (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) c.normalizedProduct_continuousOn
  · rw [interior_Ici]
    exact fun t ht=>(c.normalizedProduct_hasDerivAt_normal hf ht).differentiableAt.differentiableWithinAt
  rw [interior_Ici]
  intro t ht
  have pos : 0<t:=ht
  have hd:=c.normalizedProduct_hasDerivAt_normal hf pos
  rw [hd.deriv]
  apply sub_nonpos.mpr
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (pow_pos (c.length_pos pos.le) 4)
  exact (mul_nonneg (by positivity) (c.oscillation_nonneg pos.le)).trans (gap t pos)

/-- Physical time offset, homogeneous of degree four under dilation. -/
def deficitTimeOffset := (2*c.length 0)^4/(36*c.initialAbsoluteTurning^4)

theorem deficit_time_pos (turn : 0<c.initialAbsoluteTurning) : 0<c.deficitTimeOffset := by
  have h := c.length_pos (le_refl 0)
  unfold deficitTimeOffset
  positivity

theorem deficit_linear_length (hf : c.IsNormalFEF) (gap : c.HasDeficitGap)
    (turn : 0<c.initialAbsoluteTurning)
    (initial : 2*c.normalizedProduct 0≤3*c.initialAbsoluteTurning^2)
    {t:ℝ} (ht:0≤t) :
    c.length t^4≤36*c.initialAbsoluteTurning^4*(c.deficitTimeOffset+t) := by
  have aux : c.length t≤2*c.length 0 ∨ c.length t^4≤4*(2*c.normalizedProduct 0)^2*t := by
    by_cases short : c.length t≤2*c.length 0
    · exact Or.inl short
    right
    have half : c.length t/2∈Icc (c.length 0) (c.length t) :=
      ⟨by linarith,by linarith [c.length_pos ht]⟩
    obtain ⟨s,hs,eq⟩ := intermediate_value_Icc ht (c.length_continuousOn.mono Icc_subset_Ici_self) half
    have sec := c.secant_sq_le_energy_drop hf hs.1 hs.2
    rw [show c.length t-c.length s=c.length s by linarith only [eq]] at sec
    have sq : c.length s^2≤t*c.energy s^2 := by
      nlinarith only [sec,mul_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg (c.energy t)),
        mul_nonneg hs.1 (sq_nonneg (c.energy s))]
    have anti := c.deficit_product_antitone hf gap self_mem_Ici hs.1 hs.1
    have asq := pow_le_pow_left₀ (c.normalizedProduct_nonneg s) anti 2
    have prod : c.length s^4≤t*(c.normalizedProduct 0)^2 := by
      have b := mul_le_mul_of_nonneg_left asq ht
      unfold normalizedProduct at b
      change c.length s^4≤t*(c.energy 0*c.length 0)^2
      linarith only [b,mul_le_mul_of_nonneg_right sq (sq_nonneg (c.length s))]
    rw [eq] at prod
    linarith only [prod]
  have eq : 36*c.initialAbsoluteTurning^4*c.deficitTimeOffset=(2*c.length 0)^4 := by
    unfold deficitTimeOffset
    field_simp
  rw [mul_add,eq]
  rcases aux with h|h
  · exact (pow_le_pow_left₀ (c.length_pos ht).le h 4).trans (le_add_of_nonneg_right (by positivity))
  · have b:=pow_le_pow_left₀ (mul_nonneg (by norm_num) (c.normalizedProduct_nonneg 0)) initial 2
    linarith only [h,mul_le_mul_of_nonneg_right b ht,show 0≤(2*c.length 0)^4 by positivity]

/-- The exponent is numerical, independent of winding, scale and the initial curve. -/
theorem deficit_power_decay (hf : c.IsNormalFEF) (gap : c.HasDeficitGap)
    (turn : 0<c.initialAbsoluteTurning)
    (initial : 2*c.normalizedProduct 0≤3*c.initialAbsoluteTurning^2)
    {t:ℝ} (ht:0≤t) :
    c.multicoverOscillation t*(c.deficitTimeOffset+t)^((1:ℝ)/18000)≤
      c.multicoverOscillation 0*c.deficitTimeOffset^((1:ℝ)/18000) := by
  let D:=c.multicoverOscillation
  let K:ℝ:=1/18000
  let B:=36*c.initialAbsoluteTurning^4
  let T:=c.deficitTimeOffset
  have bp : 0<B:=by dsimp [B];positivity
  have tp : 0<T:=c.deficit_time_pos turn
  have kb : K*B=c.initialAbsoluteTurning^4/500:=by dsimp [K,B];ring
  let W:=fun s=>D s*(T+s)^K
  have pos {s:ℝ} (hs:0≤s):0<T+s:=by linarith
  have contD : ContinuousOn D (Ici 0):=(continuousOn_const.mul c.normalizedProduct_continuousOn).sub continuousOn_const
  have cw : ContinuousOn W (Ici 0):=contD.mul ((continuousOn_const.add continuousOn_id).rpow_const (fun _ hs=>Or.inl (pos hs).ne'))
  let e:=fun s=>c.length s*c.dissipation s-c.energy s*c.lengthRate s
  have dw (s:ℝ) (hs:0<s) : HasDerivAt W ((-2*e s)*(T+s)^K+D s*(K*(T+s)^(K-1))) s:=by
    have d : HasDerivAt D (-2*e s) s:=by
      apply (((c.normalizedProduct_hasDerivAt_normal hf hs).const_mul 2).sub_const (c.initialAbsoluteTurning^2)).congr_deriv
      dsimp [e];ring
    have power:=((hasDerivAt_id s).const_add T).rpow_const (p:=K) (Or.inl (pos hs.le).ne')
    simpa only [W,Pi.mul_def,id_eq,mul_one,one_mul] using d.mul power
  have anti : AntitoneOn W (Ici 0):=by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) cw
    · rw [interior_Ici];exact fun s hs=>(dw s hs).differentiableAt.differentiableWithinAt
    rw [interior_Ici]
    intro s hs
    have ht0 : 0<s:=hs
    rw [(dw s ht0).deriv]
    have nd:=(c.deficit_product_antitone hf gap).derivWithin_nonpos (x:=s)
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht0),(c.normalizedProduct_hasDerivAt_normal hf ht0).deriv] at nd
    have ep : 0≤e s:=by dsimp [e];linarith only [nd]
    have key:=gap s ht0
    have en:=mul_le_mul_of_nonneg_right (c.deficit_linear_length hf gap turn initial ht0.le) ep
    change c.initialAbsoluteTurning^4/1000*D s≤c.length s^4*e s at key
    change c.length s^4*e s≤B*(T+s)*e s at en
    have ineq : D s*K≤2*e s*(T+s):=by
      apply le_of_mul_le_mul_right (a:=B) _ bp
      rw [mul_assoc,kb]
      linarith only [key,en]
    have fac : (T+s)^K=(T+s)^(K-1)*(T+s):=by
      simpa only [sub_add_cancel,Real.rpow_one] using (Real.rpow_add (pos ht0.le) (K-1) 1)
    rw [fac]
    nlinarith only [mul_le_mul_of_nonneg_right ineq (Real.rpow_nonneg (pos ht0.le).le (K-1))]
  simpa only [W,D,K,T,add_zero] using anti self_mem_Ici ht ht


theorem deficit_oscillation_limit (hf : c.IsNormalFEF) (gap : c.HasDeficitGap)
    (turn : 0<c.initialAbsoluteTurning)
    (initial : 2*c.normalizedProduct 0≤3*c.initialAbsoluteTurning^2) :
    Tendsto c.multicoverOscillation atTop (𝓝 0) := by
  let K:ℝ:=1/18000
  let T:=c.deficitTimeOffset
  have hp : 0<K:=by dsimp [K];norm_num
  have tp : 0<T:=c.deficit_time_pos turn
  have lim : Tendsto (fun t:ℝ=>c.multicoverOscillation 0*T^K/(T+t)^K) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hp).comp (tendsto_const_nhds.add_atTop tendsto_id))
  apply squeeze_zero' _ _ lim
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact c.oscillation_nonneg ht
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg tp ht) _)).mpr
      (c.deficit_power_decay hf gap turn initial ht)

end LengthGrowth.ActualFlow.ForwardImmersion
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.physical_deficit_gap
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.deficit_power_decay
#print axioms LengthGrowth.ActualFlow.ForwardImmersion.deficit_oscillation_limit
