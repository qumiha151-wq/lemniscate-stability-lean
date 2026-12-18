import SolitonClassification.HillReturn.Secants
import SolitonClassification.HillReturn.Return

/-! # Existence of arcs and the local inverse of the four shooting equations -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.HillReturn

open Metric Real
open scoped NNReal

/-- Picard on an arbitrary fixed interval near an equilibrium trajectory.
An exponential weight gives a contraction without cutting the interval up. -/
structure Window (P : ℝ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  pos : 0 < P
  R : ℝ
  K : ℝ
  radius : 0 < R
  lipschitz : 0 < K
  F : ℝ → E → E
  cont : ContinuousOn (Function.uncurry F) (Icc 0 P ×ˢ closedBall 0 R)
  vanishes : ∀ x, F x 0 = 0
  lip : ∀ x ∈ Icc 0 P, ∀ y z : E, ‖y‖ ≤ R → ‖z‖ ≤ R →
    ‖F x y - F x z‖ ≤ K * ‖y-z‖

namespace Window
variable {P : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (W : Window P E)

def weight (x : ℝ) := Real.exp (2*W.K*x)
theorem weight_pos (x) : 0 < W.weight x := Real.exp_pos _
theorem weight_ge {x : ℝ} (hx : 0 ≤ x) : 1 ≤ W.weight x :=
  Real.one_le_exp_iff.mpr (mul_nonneg (mul_nonneg (by norm_num) W.lipschitz.le) hx)

def scale := W.R / W.weight P
theorem scale_pos : 0 < W.scale := div_pos W.radius (W.weight_pos _)

abbrev Path (P : ℝ) (E : Type) [NormedAddCommGroup E] := C(Icc 0 P,E)
abbrev Band := ↥(closedBall (0 : Path P E) W.scale)

def extend (f : W.Band) (t : ℝ) : E :=
  W.weight (projIcc 0 P W.pos.le t) • f.val (projIcc 0 P W.pos.le t)

theorem extend_val (f : W.Band) {t} (ht : t ∈ Icc 0 P) :
    W.extend f t = W.weight t • f.val ⟨t,ht⟩ := by
  simp only [extend,projIcc_of_mem _ ht]

theorem extend_bound (f : W.Band) (t) : ‖W.extend f t‖ ≤ W.R := by
  let u := projIcc 0 P W.pos.le t
  have n : ‖f.val‖ ≤ W.scale := by simpa only [Metric.mem_closedBall,dist_zero_right] using f.property
  have e : W.weight u ≤ W.weight P :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left u.property.2
      (mul_nonneg (by norm_num) W.lipschitz.le))
  change ‖W.weight u • f.val u‖ ≤ W.R
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (W.weight_pos _)]
  apply (mul_le_mul e ((f.val.norm_coe_le_norm u).trans n) (norm_nonneg _) (W.weight_pos _).le).trans
  rw [scale,mul_div_cancel₀ _ (W.weight_pos _).ne']

def velocity (f : W.Band) (t : ℝ) := W.F (projIcc 0 P W.pos.le t) (W.extend f t)

theorem velocity_cont (f : W.Band) : Continuous (W.velocity f) := by
  have u : Continuous (projIcc 0 P W.pos.le) := continuous_projIcc
  have a : Continuous (W.extend f) :=
    (show Continuous W.weight by unfold weight; fun_prop).comp
      (continuous_subtype_val.comp u) |>.smul (f.val.continuous.comp u)
  exact W.cont.comp_continuous ((continuous_subtype_val.comp u).prodMk a)
    (fun t => ⟨(projIcc 0 P W.pos.le t).property,by simpa [Metric.mem_closedBall] using W.extend_bound f t⟩)

variable [CompleteSpace E]

def candidate (y : E) (f : W.Band) (x : ℝ) := y + ∫ t in (0:ℝ)..x, W.velocity f t

theorem candidate_deriv (y : E) (f : W.Band) (x : ℝ) :
    HasDerivAt (W.candidate y f) (W.velocity f x) x :=
  (intervalIntegral.integral_hasDerivAt_right ((W.velocity_cont f).intervalIntegrable _ _)
    ((W.velocity_cont f).stronglyMeasurableAtFilter _ _) (W.velocity_cont f).continuousAt).const_add y

def step (y : E) (f : W.Band) : Path P E :=
  ⟨fun x => (W.weight x)⁻¹ • W.candidate y f x,by
    have a : Continuous (W.candidate y f) :=
      continuous_iff_continuousAt.mpr fun x => (W.candidate_deriv y f x).continuousAt
    exact (((show Continuous W.weight by unfold weight;fun_prop).inv₀
      (fun x => (W.weight_pos x).ne')).comp continuous_subtype_val).smul (a.comp continuous_subtype_val)⟩

omit [CompleteSpace E] in
theorem majorant (x c : ℝ) :
    (∫ t in (0:ℝ)..x, W.K * (W.weight t * c)) = (W.weight x - 1)*c/2 := by
  have h (t : ℝ) : HasDerivAt (fun u => W.weight u * c / 2) (W.K * (W.weight t * c)) t := by
    apply (((((hasDerivAt_id' t).const_mul (2*W.K)).exp).mul_const c).div_const 2).congr_deriv
    unfold weight;ring
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=x) (fun t _ => h t)
    ((show Continuous (fun t => W.K * (W.weight t * c)) by unfold weight;fun_prop).intervalIntegrable _ _)
  rw [e,show W.weight 0 = 1 by simp [weight]]
  ring

theorem step_diff (y : E) (f g : W.Band) : ‖W.step y f - W.step y g‖ ≤ 1/2 * ‖f.val-g.val‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  have m : ‖∫ t in (0:ℝ)..(x:ℝ), W.velocity f t - W.velocity g t‖ ≤
      ∫ t in (0:ℝ)..(x:ℝ), W.K * (W.weight t * ‖f.val-g.val‖) := by
    apply intervalIntegral.norm_integral_le_of_norm_le x.property.1 (Eventually.of_forall ?_)
      ((show Continuous (fun t => W.K * (W.weight t * ‖f.val-g.val‖)) by
        unfold weight; fun_prop).intervalIntegrable _ _)
    intro t ht
    have v : t ∈ Icc (0:ℝ) P := ⟨ht.1.le,ht.2.trans x.property.2⟩
    apply (W.lip _ (projIcc 0 P W.pos.le t).property _ _ (W.extend_bound f t) (W.extend_bound g t)).trans
    apply mul_le_mul_of_nonneg_left _ W.lipschitz.le
    rw [W.extend_val f v,W.extend_val g v,←smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_pos (W.weight_pos _)]
    exact mul_le_mul_of_nonneg_left ((f.val-g.val).norm_coe_le_norm ⟨t,v⟩) (W.weight_pos t).le
  rw [W.majorant,intervalIntegral.integral_sub ((W.velocity_cont f).intervalIntegrable _ _)
    ((W.velocity_cont g).intervalIntegrable _ _)] at m
  change ‖(W.weight x)⁻¹ • (y + ∫ t in (0:ℝ)..(x:ℝ), W.velocity f t) -
    (W.weight x)⁻¹ • (y + ∫ t in (0:ℝ)..(x:ℝ), W.velocity g t)‖ ≤ _
  rw [←smul_sub,add_sub_add_left_eq_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (W.weight_pos _)),inv_mul_le_iff₀ (W.weight_pos _)]
  linarith [norm_nonneg (f.val-g.val)]

end Window

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

open Metric
open scoped NNReal
namespace Window
variable {P : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable (W : Window P E)

def nil : W.Band := ⟨0,mem_closedBall_self W.scale_pos.le⟩

theorem step_nil (y : E) : ‖W.step y W.nil‖ ≤ ‖y‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg y)).mpr
  intro x
  have v : W.velocity W.nil = fun _ => 0 := by funext t; simp [velocity,extend,nil,W.vanishes]
  change ‖(W.weight x)⁻¹ • W.candidate y W.nil x‖ ≤ _
  simp only [candidate,v,intervalIntegral.integral_zero,add_zero,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (W.weight_pos _))]
  exact mul_le_of_le_one_left (norm_nonneg y) (inv_le_one_of_one_le₀ (W.weight_ge x.property.1))

theorem step_mem {y : E} (hy : ‖y‖ ≤ W.scale / 2) (f : W.Band) :
    W.step y f ∈ closedBall 0 W.scale := by
  rw [Metric.mem_closedBall,dist_zero_right]
  have k := W.step_diff y f W.nil
  have t : ‖f.val‖ ≤ W.scale := by simpa only [Metric.mem_closedBall,dist_zero_right] using f.property
  rw [show W.nil.val=0 by rfl,sub_zero] at k
  have a := norm_le_norm_sub_add (W.step y f) (W.step y W.nil)
  linarith [W.step_nil y]

theorem solution {y : E} (hy : ‖y‖ ≤ W.scale/2) :
    ∃ f : ℝ → E, f 0 = y ∧ ∀ x ∈ Icc 0 P, ‖f x‖ ≤ W.R ∧ HasDerivAt f (W.F x (f x)) x := by
  let T : W.Band → W.Band := fun f => ⟨W.step y f, W.step_mem hy f⟩
  have h : ContractingWith (1/2 : ℝ≥0) T := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro f g
    change dist (W.step y f) (W.step y g) ≤ (↑(1/2 : ℝ≥0) : ℝ) * dist f.val g.val
    push_cast
    rw [dist_eq_norm,dist_eq_norm]
    exact W.step_diff y f g
  let _ : CompleteSpace W.Band := isClosed_closedBall.completeSpace_coe
  let _ : Nonempty W.Band := ⟨W.nil⟩
  let z := h.fixedPoint T
  have e : W.step y z = z.val := congrArg Subtype.val h.fixedPoint_isFixedPt
  refine ⟨W.candidate y z,by simp [candidate],?_⟩
  intro x hx
  have t : W.extend z x = W.candidate y z x := by
    have p : (W.weight x)⁻¹ • W.candidate y z x = z.val ⟨x,hx⟩ :=
      congrArg (fun f : Path P E => f ⟨x,hx⟩) e
    rw [W.extend_val z hx,←p,smul_inv_smul₀ (W.weight_pos _).ne']
  refine ⟨t ▸ W.extend_bound z x,?_⟩
  apply (W.candidate_deriv y z x).congr_deriv
  simp [velocity,projIcc_of_mem _ hx,t]

end Window

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

namespace Phase
open Metric
variable {P : ℝ} (Q : Profile P)

theorem regular_small :
    ∃ r > 0, ∀ x ∈ Icc 0 P, ∀ y, ‖y‖ < r → regular Q x y := by
  let A : Set (ℝ × State) := {p | regular Q p.1 p.2}
  have v : Icc (0:ℝ) P ×ˢ ({0} : Set State) ⊆ interior A := by
    rintro ⟨x,y⟩ ⟨_,hy⟩
    change y = 0 at hy
    subst y
    rw [mem_interior_iff_mem_nhds]
    have u := (amp_smooth.continuous.comp continuous_snd).continuousAt
      (x:= (x,(0:State)))
    have t := (speed_smooth Q x 0 (by simp)).continuousAt
    exact inter_mem (u (lt_mem_nhds (regular_zero Q x).1))
      (t (lt_mem_nhds (regular_zero Q x).2))
  obtain ⟨a,b,_,ob,sa,sb,d⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    isOpen_interior v
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (ob.mem_nhds (sb (mem_singleton (0:State))))
  refine ⟨r,hr,fun x hx y hy => ?_⟩
  change (x,y) ∈ A
  exact interior_subset (d (show (x,y) ∈ a ×ˢ b from
    ⟨sa hx,hb (by simpa [Metric.mem_ball] using hy)⟩))

theorem field_cont {x y} (h : regular Q x y) :
    ContinuousAt (Function.uncurry (field Q)) (x,y) := by
  have u := Q.cq
  have v := Q.cp
  have c := h.1.ne'
  have d := h.2.ne'
  have a := (speed_smooth Q x y h.1).continuousAt
  have ca : ContinuousAt (fun z : ℝ × State => speed Q z.1 z.2) (x,y) := a
  have b := (push_smooth Q).continuous.continuousAt (x:=(x,y))
  have cb : ContinuousAt (fun z : ℝ × State => push Q z.1 z.2) (x,y) := b
  have s : ContinuousAt (fun z : ℝ × State => amp z.2) (x,y) :=
    (amp_smooth.continuous.comp continuous_snd).continuousAt
  unfold Function.uncurry field rhs turn quart
  fun_prop (disch := simp [c,d])

theorem field_lip {r K : ℝ} (d : quiet Q K 1 r) {x} (hx : x ∈ Icc 0 P)
    {y z : Aug} (hy : ‖y‖ < r) (hz : ‖z‖ < r) :
    ‖field Q x y.1 - field Q x z.1‖ ≤ (K+1) * ‖y-z‖ := by
  have a := d.2.2.2.2 _ hx y.1 z.1 ((norm_fst_le _).trans_lt hy) ((norm_fst_le _).trans_lt hz)
  rw [one_mul] at a
  have b := a.trans (norm_fst_le (y-z))
  have t := (matrix Q x).le_of_opNorm_le (d.2.2.2.1 x hx) (y-z)
  have e : field Q x y.1 - field Q x z.1 =
      (err Q x y.1 - err Q x z.1) + matrix Q x (y-z) := by
    rw [map_sub]
    change field Q x y.1 - field Q x z.1 =
      (field Q x y.1 - matrix Q x y - (field Q x z.1 - matrix Q x z)) + (matrix Q x y - matrix Q x z)
    abel
  rw [e,add_mul,one_mul,add_comm (K*_)]
  exact (norm_add_le _ _).trans (add_le_add b t)

theorem nearby_arcs {s : ℝ} (hs : 0 < s) :
    ∀ᶠ y in 𝓝 (0:State), ∃ f, arc Q s f ∧ (f 0).1 = y := by
  obtain ⟨l,hl,h⟩ := regular_small Q
  obtain ⟨K,hK,b⟩ := LinearODE.coefficient_bound (matrix_cont Q) P
  obtain ⟨r,hr,w⟩ := (field_flat Q).small (P:=P) one_pos
  have d : quiet Q K 1 r := ⟨hK,zero_le_one,le_rfl,fun x hx => b x
    (by rw [abs_of_nonneg hx.1];exact hx.2),w⟩
  obtain ⟨R,hR,p⟩ := exists_between (lt_min hs (lt_min hl hr))
  have t := lt_min_iff.mp p
  have k := lt_min_iff.mp t.2
  let W : Window P Aug :=
    { pos := Q.pos
      R := R
      K := K+1
      radius := hR
      lipschitz := by linarith
      F := fun x y => field Q x y.1
      cont := by
        rintro ⟨x,y⟩ ⟨hx,hy⟩
        have u : ‖y‖ ≤ R := by simpa [mem_closedBall] using hy
        have c := field_cont Q (h x hx y.1 ((norm_fst_le _).trans_lt (u.trans_lt k.1)))
        exact (c.comp (f:=fun z : ℝ × Aug => (z.1,z.2.1)) (show ContinuousAt (fun z : ℝ × Aug => (z.1,z.2.1)) (x,y) by
          fun_prop)).continuousWithinAt
      vanishes := by intro x; simp [field]
      lip := fun _ hx _ _ a b => field_lip Q d hx (a.trans_lt k.2) (b.trans_lt k.2) }
  filter_upwards [Metric.ball_mem_nhds (0:State) (half_pos W.scale_pos)] with y hy
  have u : ‖(y,(0:ℝ))‖ ≤ W.scale/2 := by
    simpa [mem_ball,Prod.norm_def] using (show dist y 0 ≤ W.scale/2 from le_of_lt hy)
  obtain ⟨f,z,hf⟩ := W.solution u
  refine ⟨f,⟨by rw [z],?_⟩,by rw [z]⟩
  intro x hx
  exact ⟨((norm_fst_le _).trans (hf x hx).1).trans_lt t.1,(hf x hx).2⟩

end Phase

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

namespace Shooting
open Phase Reduction Metric
variable {P : ℝ} (Q : Profile P)

/-- Two initial odd data, the final odd datum and the accumulated angle. -/
def conditions (P : ℝ) (f : ℝ → Aug) : State :=
  ((f 0).1.2.2.1,(f 0).1.2.2.2,(f P).1.2.2.1,(f P).2)

def linear : State →L[ℝ] State where
  toFun v := (v.2.2.1,v.2.2.2,(transfer Q v).1.2.2.1,(transfer Q v).2)
  map_add' v w := by ext <;> simp
  map_smul' a v := by ext <;> simp
  cont := by fun_prop

theorem inj : Function.Injective (linear Q) := by
  obtain ⟨D⟩ := Q.paired
  intro u v h
  have e : linear Q (u-v) = 0 := by rw [map_sub,h,sub_self]
  change ((u-v).2.2.1,(u-v).2.2.2,(path Q (u-v) P).2.2.1,angle Q (u-v) P) =
    ((0:ℝ),0,0,0) at e
  simp only [Prod.mk.injEq] at e
  exact sub_eq_zero.mp (no_kernel D _ e.2.1 e.1 e.2.2.1 e.2.2.2)

def iso : State ≃L[ℝ] State := ContinuousLinearEquiv.ofBijective (linear Q)
  (LinearMap.ker_eq_bot.mpr (inj Q))
  (LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective
    (f:=(linear Q).toLinearMap) (inj Q)))

theorem family :
    ∃ F : State → ℝ → Aug, F 0 = 0 ∧
    ∀ s > 0, ∀ᶠ y in 𝓝 (0:State), arc Q s (F y) ∧ (F y 0).1 = y := by
  obtain ⟨r,hr,_,k⟩ := approximable Q one_pos
  classical
  let F := fun y : State => if y = 0 then (0 : ℝ → Aug) else
    if a : ∃ f, arc Q r f ∧ (f 0).1 = y then a.choose else 0
  have z : F 0 = 0 := by simp [F]
  refine ⟨F,z,?_⟩
  intro s hs
  filter_upwards [nearby_arcs Q (lt_min hs hr)] with y hy
  obtain ⟨g,t,a⟩ := hy
  have h := t.smaller (min_le_right s r)
  by_cases p : y = 0
  · rw [p,z]
    simp [arc,field,hs]
    exact fun x _ _ => hasDerivAt_const x (0:Aug)
  have m : ∃ f, arc Q r f ∧ (f 0).1 = y := ⟨g,h,a⟩
  have d : arc Q r (F y) ∧ (F y 0).1 = y := by
    simp only [F,p,if_false,dif_pos m]
    exact m.choose_spec
  have eq := k d.1 h (d.2.trans a.symm)
  refine ⟨⟨d.1.1,?_⟩,d.2⟩
  intro x hx
  have e := (t.smaller (min_le_left s r)).2 x hx
  exact ⟨by rw [eq hx];exact e.1,(d.1.2 x hx).2⟩

theorem strict {F : State → ℝ → Aug}
    (b : ∀ s > 0, ∀ᶠ y in 𝓝 (0:State), arc Q s (F y) ∧ (F y 0).1 = y) :
    HasStrictFDerivAt (fun y => conditions P (F y)) (iso Q : State →L[ℝ] State) 0 := by
  apply HasStrictFDerivAt.of_isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro ε he
  obtain ⟨r,hr,h,_⟩ := approximable Q he
  filter_upwards [prod_mem_nhds (b r hr) (b r hr)] with p hp
  rcases p with ⟨x,y⟩
  obtain ⟨⟨f,u⟩,⟨g,v⟩⟩ := hp
  have t := h f g
  rw [u,v] at t
  have z : 0 ≤ ε * ‖x-y‖ := by positivity
  change ‖conditions P (F x) - conditions P (F y) - linear Q (x-y)‖ ≤ ε * ‖x-y‖
  have apply_l (v) : linear Q v = (v.2.2.1,v.2.2.2,(transfer Q v).1.2.2.1,(transfer Q v).2) := rfl
  simp only [conditions,u,v,apply_l,Prod.norm_def,
    Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,max_le_iff] at t z ⊢
  exact ⟨z,z,t.1.2.2.1,t.2⟩

theorem coordinate :
    (∃ r > 0, ∀ ⦃f g⦄, arc Q r f → arc Q r g → conditions P f = conditions P g →
        EqOn f g (Icc 0 P)) ∧
    (∀ s > 0, ∀ᶠ w in 𝓝 (0:State), ∃ f, arc Q s f ∧ conditions P f = w) := by
  obtain ⟨F,z,b⟩ := family Q
  have d := strict Q b
  let B := fun y => conditions P (F y)
  have v : B 0 = 0 := by simp [B,z,conditions]
  constructor
  · obtain ⟨r,hr,_,k⟩ := approximable Q one_pos
    let e := d.toOpenPartialHomeomorph B
    have m : e.source ∈ 𝓝 (0:State) := e.open_source.mem_nhds d.mem_toOpenPartialHomeomorph_source
    obtain ⟨s,hs,l⟩ := Metric.mem_nhds_iff.mp (inter_mem m (b r hr))
    have w {f} (a : arc Q (min r s) f) : (f 0).1 ∈ e.source ∧ B (f 0).1 = conditions P f := by
      have c := (a.2 0 (left_mem_Icc.mpr Q.pos.le)).1.trans_le (min_le_right r s)
      have u := l (show (f 0).1 ∈ ball (0:State) s by rwa [mem_ball,dist_zero_right])
      have eq := k u.2.1 (a.smaller (min_le_left _ _)) u.2.2
      exact ⟨u.1,by simp only [B,conditions,eq (left_mem_Icc.mpr Q.pos.le),
        eq (right_mem_Icc.mpr Q.pos.le)]⟩
    refine ⟨min r s,lt_min hr hs,?_⟩
    intro f g a c h
    exact k (a.smaller (min_le_left _ _)) (c.smaller (min_le_left _ _))
      (e.injOn (w a).1 (w c).1 ((w a).2.trans (h.trans (w c).2.symm)))
  · intro s hs
    have a : map B (𝓝 0) = 𝓝 (0:State) := d.map_nhds_eq_of_equiv.trans (congrArg _ v)
    rw [←a,Filter.eventually_map]
    filter_upwards [b s hs] with y hy
    exact ⟨F y,hy.1,rfl⟩

end Shooting

end ClosedSimilarity.HillReturn

#print axioms ClosedSimilarity.HillReturn.Window.step_diff
#print axioms ClosedSimilarity.HillReturn.Window.solution
#print axioms ClosedSimilarity.HillReturn.Phase.nearby_arcs
#print axioms ClosedSimilarity.HillReturn.Shooting.coordinate
