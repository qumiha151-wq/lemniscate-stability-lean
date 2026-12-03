import Migration.AngularMeshSeparation
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Height estimates for a curvature-bounded deformation in the normal L² metric. -/
noncomputable section
open Set MeasureTheory
set_option backward.isDefEq.respectTransparency false
namespace MigrationGeometry.HeightDeficit

/-- A bounded substitute for positive depth. Its squared value has no kink at zero. -/
def cappedDepth (c d : ℝ) : ℝ := max 0 d / (1+c*max 0 d)

theorem depth_mono {c d e : ℝ} (hc : 0 ≤ c) (de : d ≤ e) :
    cappedDepth c d ≤ cappedDepth c e := by
  have a := le_max_left 0 d
  have b := le_max_left 0 e
  have ab := max_le_max_left 0 de
  unfold cappedDepth
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [ab]

/-- The vertical derivative and the change of arclength share a unit budget. -/
theorem normal_density_budget {c d k n : ℝ} (hc : 0 ≤ c)
    (hk : |k| ≤ 2*c) (hn : |n| ≤ 1) :
    |(2*max 0 d/(1+c*max 0 d)^3)*n + k*(cappedDepth c d)^2| ≤ 2*cappedDepth c d := by
  let z := max 0 d
  have zn : 0 ≤ z := le_max_left _ _
  have den : 0 < 1+c*z := by positivity
  have one : |(2*z/(1+c*z)^3)*n| ≤ 2*z/(1+c*z)^3 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*z/(1+c*z)^3)]
    exact mul_le_of_le_one_right (by positivity) hn
  have two : |k*(z/(1+c*z))^2| ≤ 2*c*(z/(1+c*z))^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg (z/(1+c*z)))]
    exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)
  have h := (abs_add_le ((2*z/(1+c*z)^3)*n) (k*(z/(1+c*z))^2)).trans (add_le_add one two)
  refine h.trans ?_
  change 2*z/(1+c*z)^3+2*c*(z/(1+c*z))^2 ≤ 2*(z/(1+c*z))
  field_simp
  nlinarith [mul_nonneg hc (sq_nonneg z)]

/-- Regularizing the square root also controls shape paths that start at zero mass. -/
theorem mass_of_normal_length {M rate S : ℝ → ℝ} {T : ℝ} (tp : 0 < T)
    (cm : ContinuousOn M (Icc 0 T)) (cr : ContinuousOn rate (Icc 0 T))
    (cs : ContinuousOn S (Icc 0 T)) (nn : ∀ t ∈ Icc 0 T, 0 ≤ M t)
    (sn : ∀ t ∈ Icc 0 T, 0 ≤ S t) (start : M 0=0)
    (diff : ∀ t ∈ Ioo 0 T, HasDerivAt M (rate t) t)
    (speed : ∀ t ∈ Icc 0 T, rate t ≤ 2*Real.sqrt (M t)*S t) :
    Real.sqrt (M T) ≤ ∫ t in (0:ℝ)..T,S t := by
  apply le_of_forall_pos_le_add
  intro ε ep
  let V := fun t => rate t/(2*Real.sqrt (M t+ε^2))
  have pos (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < M t+ε^2 := add_pos_of_nonneg_of_pos (nn t ht) (sq_pos_of_pos ep)
  have cv : ContinuousOn V (Icc 0 T) := cr.div ((cm.add continuousOn_const).sqrt.const_mul _)
    (fun t ht=>mul_ne_zero (by norm_num) (Real.sqrt_pos.2 (pos t ht)).ne')
  have der (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (fun t => Real.sqrt (M t+ε^2)) (V t) t :=
    ((diff t ht).add_const _).sqrt (pos t ⟨ht.1.le,ht.2.le⟩).ne'
  have vInt : IntervalIntegrable V volume 0 T := cv.intervalIntegrable_of_Icc tp.le
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le tp.le
    ((cm.add continuousOn_const).sqrt) der vInt
  have integralBound := intervalIntegral.integral_mono_on (μ:=volume) tp.le vInt
    (cs.intervalIntegrable_of_Icc tp.le) (fun t ht => show V t ≤ S t by
      apply (div_le_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.2 (pos t ht)))).mpr
      have m := mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (show M t ≤ M t+ε^2 by linarith [sq_nonneg ε])) (sn t ht)
      linarith only [m,speed t ht])
  rw [ft] at integralBound
  simp only [Pi.add_apply,start,zero_add,Real.sqrt_sq ep.le] at integralBound
  have m := Real.sqrt_le_sqrt (show M T ≤ M T+ε^2 by linarith [sq_nonneg ε])
  linarith only [integralBound,m]

/-- At a stationary height, a bound for the second derivative costs only
half the curvature times squared arclength in either direction. -/
theorem stationary_height_cap {Y v w : ℝ → ℝ} {x K : ℝ}
    (dy : ∀ s,HasDerivAt Y (v s) s) (dv : ∀ s,HasDerivAt v (w s) s)
    (cap : ∀ s, |w s| ≤ K) (stationary : v x=0) (s : ℝ) :
    Y s ≤ Y x + K*(s-x)^2/2 := by
  have cv := continuous_iff_continuousAt.mpr fun s=>(dv s).continuousAt
  have lip (u : ℝ) : |v u| ≤ K*|u-x| := by
    have b := (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun z _=>(dv z).differentiableAt) (fun z _=>(dv z).deriv ▸ cap z) (mem_univ x) (mem_univ u)
    simpa only [Real.norm_eq_abs,stationary,sub_zero] using b
  let Q := fun z : ℝ => K*(z-x)^2/2
  have dq (z : ℝ) : HasDerivAt Q (K*(z-x)) z := by
    apply (((((hasDerivAt_id z).sub_const x).pow 2).const_mul K).div_const 2).congr_deriv
    dsimp; ring
  have cp : Continuous (fun z : ℝ=>K*(z-x)) := by fun_prop
  have qx : Q x=0 := by simp [Q]
  rcases le_total x s with xs|sx
  · have b := intervalIntegral.integral_mono_on (μ:=volume) xs (cv.intervalIntegrable ..)
      (cp.intervalIntegrable ..) (fun z hz=>show v z ≤ K*(z-x) by
        simpa only [abs_of_nonneg (sub_nonneg.mpr hz.1)] using (le_abs_self _).trans (lip z))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _=>dy z) (cv.intervalIntegrable ..),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _=>dq z) (cp.intervalIntegrable ..),qx,sub_zero] at b
    dsimp only [Q] at b
    linarith only [b]
  · have b := intervalIntegral.integral_mono_on (μ:=volume) sx (cp.intervalIntegrable ..)
      (cv.intervalIntegrable ..) (fun z hz=>show K*(z-x) ≤ v z by
        have a := (abs_le.mp (lip z)).1
        rw [abs_of_nonpos (sub_nonpos.mpr hz.2)] at a
        linarith only [a])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _=>dy z) (cv.intervalIntegrable ..),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _=>dq z) (cp.intervalIntegrable ..),qx,zero_sub] at b
    dsimp only [Q] at b
    linarith only [b]

/-- Positive arclength near a stationary contact forces a definite mass of the
saturated height test, on a full period and with no choice of parameter alignment. -/
theorem contact_capped_mass {Y v w : ℝ → ℝ} {x P K g H r : ℝ}
    (dy : ∀ s,HasDerivAt Y (v s) s) (dv : ∀ s,HasDerivAt v (w s) s)
    (cap : ∀ s, |w s| ≤ K) (stationary : v x=0) (contact : Y x≤H)
    (per : Function.Periodic Y P) (rn : 0 ≤ r) (room : 2*r ≤ P) :
    2*r*(cappedDepth (K/2) (g-K*r^2/2))^2 ≤
      ∫ s in (0:ℝ)..P, (cappedDepth (K/2) (H+g-Y s))^2 := by
  have kn := (abs_nonneg _).trans (cap x)
  have cn : 0 ≤ K/2 := by positivity
  let F := fun s => (cappedDepth (K/2) (H+g-Y s))^2
  have cy := continuous_iff_continuousAt.mpr fun s=>(dy s).continuousAt
  have dep : Continuous (cappedDepth (K/2)) :=
    (continuous_const.max continuous_id).div
      (continuous_const.add ((continuous_const.max continuous_id).const_mul _))
      (fun z=>ne_of_gt (show 0<1+K/2*max 0 z by positivity))
  have cf : Continuous F := (dep.comp (continuous_const.sub cy)).pow 2
  have pf : Function.Periodic F P := fun s => by simp only [F,per s]
  have subset := intervalIntegral.integral_mono_interval (μ:=volume) (f:=F)
    (le_refl (x-r)) (show x-r≤x+r by linarith) (show x+r≤x-r+P by linarith)
    (Filter.Eventually.of_forall fun s => sq_nonneg _) (cf.intervalIntegrable ..)
  rw [pf.intervalIntegral_add_eq (x-r) 0,zero_add] at subset
  have m := intervalIntegral.integral_mono_on (μ:=volume) (show x-r≤x+r by linarith)
    (f:=fun _ => (cappedDepth (K/2) (g-K*r^2/2))^2) intervalIntegrable_const (cf.intervalIntegrable ..)
    (fun s hs => show (cappedDepth (K/2) (g-K*r^2/2))^2 ≤ F s by
      have dist : |s-x| ≤ r := abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩
      have sq : (s-x)^2 ≤ r^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) dist 2
      have height := stationary_height_cap dy dv cap stationary s
      apply pow_le_pow_left₀ (div_nonneg (le_max_left 0 _) (by positivity))
      apply depth_mono cn
      linarith only [height,contact,mul_le_mul_of_nonneg_left sq kn])
  rw [intervalIntegral.integral_const,smul_eq_mul,show x+r-(x-r)=2*r by ring] at m
  exact m.trans subset

/-- Integration of both parabolic flanks retains the full curvature-based
contact mass, including its coefficient in the physical arclength variable. -/
theorem parabolic_contact_mass {Y v w : ℝ → ℝ} {x P K g H r : ℝ}
    (dy : ∀ s,HasDerivAt Y (v s) s) (dv : ∀ s,HasDerivAt v (w s) s)
    (cap : ∀ s, |w s| ≤ K) (stationary : v x=0) (contact : Y x≤H)
    (per : Function.Periodic Y P) (rn : 0 ≤ r) (room : 2*r ≤ P)
    (gap : K*r^2/2 ≤ g) :
    2*(g^2*r-g*K*r^3/3+K^2*r^5/20)/(1+(K/2)*g)^2 ≤
      ∫ s in (0:ℝ)..P,(cappedDepth (K/2) (H+g-Y s))^2 := by
  have kn := (abs_nonneg _).trans (cap x)
  have cn : 0≤K/2 := by positivity
  have gn : 0≤g := (by positivity : 0 ≤ K*r^2/2).trans gap
  have den : 0<1+(K/2)*g := by positivity
  let F := fun s => (cappedDepth (K/2) (H+g-Y s))^2
  have cy := continuous_iff_continuousAt.mpr fun s=>(dy s).continuousAt
  have dep : Continuous (cappedDepth (K/2)) :=
    (continuous_const.max continuous_id).div
      (continuous_const.add ((continuous_const.max continuous_id).const_mul _))
      (fun z=>ne_of_gt (show 0<1+K/2*max 0 z by positivity))
  have cf : Continuous F := (dep.comp (continuous_const.sub cy)).pow 2
  have pf : Function.Periodic F P := fun s => by simp only [F,per s]
  let B := fun s : ℝ=>((g-K*s^2/2)/(1+(K/2)*g))^2
  have cb : Continuous B := by dsimp [B]; fun_prop
  have lower (s : ℝ) (hs : s∈Icc 0 r) (y : ℝ) (h : (y-x)^2=s^2) : B s ≤ F y := by
    have sq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 2) kn
    let d := g-K*s^2/2
    have dn : 0≤d := by dsimp [d]; linarith only [sq,gap]
    have dg : d≤g := by dsimp [d]; linarith only [mul_nonneg kn (sq_nonneg s)]
    have head : d/(1+K/2*g) ≤ cappedDepth (K/2) d := by
      unfold cappedDepth
      rw [max_eq_right dn]
      exact div_le_div_of_nonneg_left dn (by positivity) (by linarith only [mul_le_mul_of_nonneg_left dg cn])
    have e := stationary_height_cap dy dv cap stationary y
    rw [h] at e
    apply pow_le_pow_left₀ (div_nonneg dn den.le)
    exact head.trans (depth_mono cn (by dsimp [d]; linarith only [e,contact]))
  have left : Continuous (fun s : ℝ=>F (x-s)) := cf.comp (continuous_const.sub continuous_id)
  have right : Continuous (fun s : ℝ=>F (x+s)) := cf.comp (continuous_const.add continuous_id)
  have b := intervalIntegral.integral_mono_on (μ:=volume) rn ((cb.const_mul 2).intervalIntegrable ..)
    ((left.add right).intervalIntegrable ..) (fun s hs=>show 2*B s ≤ F (x-s)+F (x+s) by
      linarith only [lower s hs (x-s) (by ring),lower s hs (x+s) (by ring)])
  let Q := fun s : ℝ=>2*(g^2*s-g*K*s^3/3+K^2*s^5/20)/(1+(K/2)*g)^2
  have dq (s : ℝ) : HasDerivAt Q (2*B s) s := by
    have d := hasDerivAt_id s
    have a := (d.const_mul (g^2)).sub (((d.pow 3).const_mul (g*K)).div_const 3)
    have b := a.add (((d.pow 5).const_mul (K^2)).div_const 20)
    apply ((b.const_mul 2).div_const ((1+K/2*g)^2)).congr_deriv
    dsimp [B]
    rw [div_pow]
    ring
  change (∫s in (0:ℝ)..r,2*B s) ≤ ∫s in (0:ℝ)..r,F (x-s)+F (x+s) at b
  have qz : Q 0=0 := by simp [Q]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>dq s) ((cb.const_mul 2).intervalIntegrable ..),
    qz,sub_zero,intervalIntegral.integral_add (f:=fun s=>F (x-s)) (g:=fun s=>F (x+s))
    (left.intervalIntegrable ..) (right.intervalIntegrable ..),intervalIntegral.integral_comp_sub_left,
    intervalIntegral.integral_comp_add_left,sub_zero,add_zero,
    intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable ..) (cf.intervalIntegrable ..)] at b
  have extend := intervalIntegral.integral_mono_interval (μ:=volume) (f:=F)
    (le_refl (x-r)) (show x-r≤x+r by linarith) (show x+r≤x-r+P by linarith)
    (Filter.Eventually.of_forall fun s=>sq_nonneg _) (cf.intervalIntegrable ..)
  rw [pf.intervalIntegral_add_eq (x-r) 0,zero_add] at extend
  exact b.trans extend

/-- The numerical constants in the terminal comparison are rational. -/
theorem terminal_contact_threshold :
    let g : ℝ := 108/10000
    let K : ℝ := 71/100
    let r : ℝ := 17/100
    K*r^2/2 ≤ g ∧ (455/100000 : ℝ)^2 <
      2*(g^2*r-g*K*r^3/3+K^2*r^5/20)/(1+(K/2)*g)^2 := by norm_num

/-- Strict whole-curve separation when the terminal arclength mass is small.
The compact period supplies a single line with a positive margin. -/
theorem true_height_separates {ι : Type*} (early : ι → ℝ) {H P : ℝ}
    (initial : ∀ i,early i ≤ H) {Y v w : ℝ → ℝ}
    (dy : ∀ s,HasDerivAt Y (v s) s) (dv : ∀ s,HasDerivAt v (w s) s)
    (per : Function.Periodic Y P) (enough : 34/100 ≤ P) (cap : ∀ s,|w s| ≤ 71/100)
    (mass : (∫s in (0:ℝ)..P,(cappedDepth ((71/100)/2) (H+108/10000-Y s))^2)
      ≤ (455/100000)^2) :
    ∃ line : ℝ,(∀ i,early i<line) ∧ ∀ s,line<Y s := by
  have pp : 0<P := by linarith
  have cy := continuous_iff_continuousAt.mpr fun s=>(dy s).continuousAt
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr pp.le) cy.continuousOn
  have global (y : ℝ) : Y x ≤ Y y := by
    obtain ⟨u,hu,eq⟩ := per.exists_mem_Ico₀ pp y
    rw [eq]; exact hmin ⟨hu.1,hu.2.le⟩
  have localMin : IsLocalMin Y x := Filter.Eventually.of_forall global
  have above : H < Y x := by
    by_contra! touch
    have h := parabolic_contact_mass (K:=71/100) (g:=108/10000) (r:=17/100)
      dy dv cap (IsLocalMin.hasDerivAt_eq_zero localMin (dy x)) touch per (by norm_num)
      (by linarith only [enough]) terminal_contact_threshold.1
    exact (not_lt_of_ge (h.trans mass)) terminal_contact_threshold.2
  exact ⟨(H+Y x)/2,fun i=>by linarith [initial i],fun s=>by linarith [global s]⟩

end MigrationGeometry.HeightDeficit
#print axioms MigrationGeometry.HeightDeficit.mass_of_normal_length
#print axioms MigrationGeometry.HeightDeficit.contact_capped_mass
#print axioms MigrationGeometry.HeightDeficit.parabolic_contact_mass
#print axioms MigrationGeometry.HeightDeficit.terminal_contact_threshold
#print axioms MigrationGeometry.HeightDeficit.true_height_separates
