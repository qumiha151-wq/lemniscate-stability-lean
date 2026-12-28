import LengthGrowth.LongChords.ZeroSequence

/-! # Compactness in the loss clock via microscopic spatial averages -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace LengthGrowth.LongChords.Recovery.Material.Zero

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}

namespace Axis
variable (w : Axis K ε m)

theorem cx : Continuous w.X := continuous_iff_continuousAt.mpr fun x => (w.dx x).continuousAt
theorem cZ : Continuous w.tangent := w.cg.mul w.ct
theorem dx' : Differentiable ℝ w.X := fun x => (w.dx x).differentiableAt
theorem dq' : Differentiable ℝ w.q := fun x => (w.dq x).differentiableAt
theorem cP : Continuous w.U₁ := ((w.cu.mul w.ct).mul w.df.continuous).div_const _
theorem cU : Continuous w.speed := (w.df.continuous.neg.mul w.cn).add
  ((continuous_iff_continuousAt.mpr fun x => by
    have e : w.v=(fun y => (w.g y*m*w.q y-(w.g y*w.p y*w.f y-ε*w.u y*deriv w.f y))/m) := by
      funext y
      apply (eq_div_iff w.mass.ne').mpr
      linarith only [w.tangential y]
    rw [e]
    exact ((((w.cg.mul continuous_const).mul w.dq'.continuous).sub
      (((w.cg.mul w.cp).mul w.df.continuous).sub
        ((continuous_const.mul w.cu).mul w.cf))).div_const _).continuousAt).mul w.ct)
theorem ccharge : Continuous w.charge :=
  w.cg.mul (continuous_const.mul (w.df.continuous.abs.add continuous_const))
theorem pcharge : Periodic w.charge := fun x => by simp only [charge,w.pg x,w.pf x]
def fee (K : ℝ) := K*2*((1+K)*K)
def bill (K : ℝ) := gain K*(1+2*K)
theorem gauge (j : total w.q=0) (x) : |w.q x|≤fee K*(1+w.cost) := by
  have k := avg_close (x:=x) (m:=w.q x) zero_lt_one w.dq'.continuous
    (fun _ e => (Frame.oscill w.cq w.dq' w.q_periodic e).trans w.variation)
  rw [avg,w.pq.intervalIntegral_add_eq x 0,zero_add,div_one,
    show (∫ u in 0..1,w.q u)=0 from j,zero_sub,abs_neg] at k
  have := w.nonneg
  exact k.trans (mul_le_mul_of_nonneg_left (by
    linarith only [pow_le_one₀ w.scale.le w.small (n:=2)]) (by positivity))

theorem account : total w.charge≤bill K*(1+w.cost) := by
  have a := w.nonneg
  have b := w.gain_pos
  have l := w.cost_nonneg
  have i := total_mon w.ccharge (g:=fun x => gain K*(w.g x*w.f x^2+2*w.g x))
    (continuous_const.mul (w.continuous_cost.add (continuous_const.mul w.cg))) (fun x => by
      rw [charge,mul_left_comm,←mul_comm (w.g x) 2,←mul_add]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (by linarith only [w.small,sq_nonneg (|w.f x|-1),sq_abs (w.f x),sq_nonneg (w.f x)])
        (w.pg' x).le) b)
  rw [total_scale,total_add w.continuous_cost (g:=fun x => 2*w.g x)
    (continuous_const.mul w.cg),total_scale] at i
  apply i.trans
  rw [bill,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ b
  change w.cost+_≤_
  linarith only [w.length,mul_nonneg a l]

end Axis

end

/-! ## Averaging the exact velocity on the microscopic scale -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}

namespace Axis
variable (w : Axis K ε m)

def flowCost (K : ℝ) := fee K*K+3*bill K

theorem scale_estimate (j : total w.q=0) :
    total (fun x => |avg ε w.speed x|)≤flowCost K*(1+w.cost) := by
  have k := w.nonneg
  have p := w.scale
  have d := w.cost_nonneg
  let Q := fee K*(1+w.cost)
  have q : 0≤Q := by unfold Q fee;positivity
  let L (x : ℝ) := Q*w.g x+w.charge x
  have cl : Continuous L := (continuous_const.mul w.cg).add w.ccharge
  have pl : Periodic L := fun x => by simp only [L,w.pg x,w.pcharge x]
  have t (x) : |avg ε w.speed x|≤avg ε L x+w.charge (x+ε)+w.charge x := by
    let z (x) := w.q x*w.tangent x+w.U₀ x
    have cz : Continuous z := (w.dq'.continuous.mul w.cZ).add w.cU₀
    have f : avg ε w.speed x=avg ε z x+(w.U₁ (x+ε)-w.U₁ x) := by
      rw [show w.speed=(fun y => z y+ε*deriv w.U₁ y) from funext w.exact_velocity,
        avg_add cz (g:=fun y => ε*deriv w.U₁ y) (continuous_const.mul w.cU₁),avg_scale]
      congr 1
      rw [avg,intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ => ((w.dU u).differentiableAt).hasDerivAt) (w.cU₁.intervalIntegrable _ _)]
      field_simp
    have a : |avg ε z x|≤avg ε L x := by
      apply (avg_abs p z x).trans
      apply avg_mon p cz.abs cl
      intro y _
      apply (abs_add_le _ _).trans
      rw [abs_mul]
      exact add_le_add (mul_le_mul (w.gauge j y) (w.zbd y) (abs_nonneg _) q) (w.u0_bound y)
    rw [f,add_assoc]
    exact (abs_add_le _ _).trans (add_le_add a ((abs_sub _ _).trans
      (add_le_add (w.u1_bound _) (w.u1_bound _))))
  have cs : Continuous fun x => w.charge (x+ε) := w.ccharge.comp (continuous_id.add continuous_const)
  have r := total_mon (g:=fun x => avg ε L x+w.charge (x+ε)+w.charge x) (avg_cont w.cU ε).abs
    (((avg_cont cl ε).add cs).add w.ccharge) t
  rw [total_add (f:=fun x => avg ε L x+w.charge (x+ε)) ((avg_cont cl ε).add cs) w.ccharge,total_add (avg_cont cl ε) cs,
    total_avg p cl pl,total_shift w.pcharge] at r
  unfold L at r
  rw [total_add (f:=fun x => Q*w.g x) (continuous_const.mul w.cg) w.ccharge,total_scale] at r
  apply r.trans
  have i := mul_le_mul_of_nonneg_left w.length q
  unfold Q at *
  unfold flowCost
  linarith only [i,w.account]

end Axis

end

/-! ## A spatial primitive and its approximation by averages -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
variable {f g l q u₁ v₁ X₁ X₂ : ℝ → ℝ}

theorem prim_abs (i : Continuous f) (j : x∈Icc 0 1) :
    |prim f x|≤total (fun y => |f y|) := by
  apply (intervalIntegral.abs_integral_le_integral_abs j.1).trans
  exact intervalIntegral.integral_mono_interval le_rfl j.1 j.2
    (Eventually.of_forall fun _ => abs_nonneg _) (i.abs.intervalIntegrable _ _)

theorem prim_inc (i : Continuous f) (x y) :
    prim f y-prim f x=∫ t in x..y,f t := by
  rw [sub_eq_iff_eq_add',prim,prim]
  exact (intervalIntegral.integral_add_adjacent_intervals (i.intervalIntegrable _ _)
    (i.intervalIntegrable _ _)).symm

namespace Axis
variable (w : Axis K ε m)

theorem variation_majorant (j : x≤y) : |w.X y-w.X x|≤prim w.g y-prim w.g x := by
  rw [prim_inc w.cg,←intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => w.dx u) (w.cZ.intervalIntegrable _ _)]
  exact (intervalIntegral.abs_integral_le_integral_abs j).trans
    (intervalIntegral.integral_mono_on j (w.cZ.abs.intervalIntegrable _ _)
      (w.cg.intervalIntegrable _ _) (fun u _ => w.zbd u))

theorem osc (x) : |total w.X-w.X x|≤K := by
  have e := avg_close (x:=x) (m:=w.X x) zero_lt_one w.cx (c:=K) (fun y i => by
    apply (w.variation_majorant i.1).trans
    have j : prim w.g y≤prim w.g (x+1) := by
      rw [←sub_nonneg,prim_inc w.cg]
      exact intervalIntegral.integral_nonneg i.2 fun u _ => (w.pg' u).le
    apply (sub_le_sub j (le_refl (prim w.g x))).trans
    rw [prim_inc w.cg,w.pg.intervalIntegral_add_eq x 0,zero_add]
    exact w.length)
  rwa [avg,w.loop.intervalIntegral_add_eq x 0,zero_add,div_one] at e

theorem smooth_error (i : 0<h) :
    total (fun x => |avg h w.X x-w.X x|)≤h*K := by
  have j (x) : |avg h w.X x-w.X x|≤h*avg h w.g x := by
    apply avg_close i w.cx
    intro y a
    have d : prim w.g y≤prim w.g (x+h) := by
      rw [←sub_nonneg,prim_inc w.cg]
      exact intervalIntegral.integral_nonneg a.2 fun u _ => (w.pg' u).le
    apply (w.variation_majorant a.1).trans
    apply (sub_le_sub d (le_refl (prim w.g x))).trans
    rw [prim_inc w.cg,avg,mul_div_cancel₀ _ i.ne']
  have l := total_mon (f:=fun x => |avg h w.X x-w.X x|) (g:=fun x => h*avg h w.g x)
    ((avg_cont w.cx h).sub w.cx).abs (continuous_const.mul (avg_cont w.cg h)) j
  rw [total_scale,total_avg i w.cg w.pg] at l
  exact l.trans (mul_le_mul_of_nonneg_left w.length i.le)

end Axis

end

/-! ## Time continuity of the regularized primitive in the loss clock -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}

def rateCost (T M A : ℝ) := Axis.flowCost A*(T+M^2)
def height (T M A : ℝ) := 2*A+rateCost T M A
def accum (p : Flow T K M) (F : ℝ → ℝ → ℝ) (s x : ℝ) :=
  prim (avg (scale K) (curve p F s)) x

namespace Coordinate
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {F U V X Y W Z : ℝ → ℝ → ℝ}
variable (w₁ : Coordinate p A F U W)

include w₁
theorem large : 1≤A := by
  obtain ⟨_,w,_⟩ := w₁.frame 0 (left_mem_Icc.mpr p.duration.le)
  exact w.large

theorem rate_nn : 0≤rateCost T M A := by
  obtain ⟨_,w,_⟩ := w₁.frame 0 (left_mem_Icc.mpr p.duration.le)
  have := w.nonneg
  have := w.gain_pos
  have := p.duration
  unfold rateCost Axis.flowCost Axis.fee Axis.bill
  positivity

theorem lift_ct (D : Set ℝ) :
    ContinuousOn (Function.uncurry (accum p F)) (Icc 0 1 ×ˢ D) := by
  apply (cont_prim (w₁.family.smooth (scale K)).joint).comp_continuousOn
    (f:=fun z : ℝ × ℝ => (p.phys z.1,z.2))
  exact (p.lipschitz.1.continuousOn.comp continuousOn_fst (fun _ i => i.1)).prodMk continuousOn_snd

theorem time (j : x∈Icc 0 1) (a : t∈Icc 0 1) (b : s∈Icc 0 1) :
    dist (accum p F t x) (accum p F s x)≤rateCost T M A*dist t s := by
  let r := w₁.family.smooth (scale K)
  have l : ContinuousOn (fun y => accum p F y x) (Icc 0 1) :=
    (w₁.lift_ct (Icc 0 1)).comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ i => ⟨i,j⟩)
  apply mvt l _ a b
  intro v i
  have d := hasDerivAt_intervalIntegral_of_continuousOn
    (F:=smooth (scale K) F) (D:=smooth (scale K) U) (a:=0) (b:=x)
    r.domain r.joint.continuousOn r.jointU.continuousOn
    (fun s z y _ => r.material s z y) (mem_univ (p.phys v))
  refine ⟨_,d.comp v (p.derivative i),?_⟩
  change |prim (avg (scale K) (U (p.phys v))) x*(p.span/(1+p.loss (p.phys v)))|≤_
  obtain ⟨_,w,h⟩ := w₁.frame _ (p.within (Ioo_subset_Icc_self i))
  rw [h.velocity,h.cost]
  have a₀ := w.cost_nonneg
  have d₀ : 0≤Axis.flowCost A := by
    have := w.nonneg
    have := w.gain_pos
    unfold Axis.flowCost Axis.fee Axis.bill
    positivity
  have k := p.span_pos
  rw [abs_mul,abs_of_pos (by positivity : 0<p.span/(1+w.cost))]
  calc
    _ ≤ Axis.flowCost A*(1+w.cost)*(p.span/(1+w.cost)) :=
      mul_le_mul_of_nonneg_right ((prim_abs (avg_cont w.cU _) j).trans
        (w.scale_estimate h.gauge)) (by positivity)
    _ = Axis.flowCost A*p.span := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left p.span_up d₀
end Coordinate

end

/-! ## Position bounds and compactness of the primitives -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}

namespace Coordinate
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {F U V X Y W Z : ℝ → ℝ → ℝ}
variable (w₁ : Coordinate p A F U W)

include w₁
theorem total_eq (i : t∈Icc 0 1) : accum p F t 1=total (curve p F t) := by
  obtain ⟨_,w,l⟩ := w₁.frame _ (p.within i)
  unfold accum curve
  rw [l.curve]
  exact total_avg w.scale w.cx w.loop

theorem bound (i : t∈Icc 0 1) (x) : |curve p F t x|≤height T M A := by
  have u : (0:ℝ)∈Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have v := w₁.time (right_mem_Icc.mpr zero_le_one) i u
  rw [w₁.total_eq i,w₁.total_eq u,Real.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg i.1] at v
  obtain ⟨_,w,l⟩ := w₁.frame _ (p.within i)
  obtain ⟨_,r,j⟩ := w₁.frame _ (p.within u)
  have z : r.X 0=0 := by rw [←j.curve,p.initial,w₁.init]
  have y := r.osc 0
  rw [z,sub_zero] at y
  unfold curve at *
  rw [j.curve,l.curve] at v
  rw [l.curve,height,abs_le]
  have d := mul_le_mul_of_nonneg_left i.2 w₁.rate_nn
  constructor <;> linarith only [abs_le.mp v,abs_le.mp (w.osc x),abs_le.mp y,d]

theorem avg_bd (i : t∈Icc 0 1) (x : ℝ) :
    |avg (scale K) (curve p F t) x|≤height T M A := by
  have e := w₁.bound i
  obtain ⟨_,w,l⟩ := w₁.frame _ (p.within i)
  unfold curve at *
  rw [l.curve] at e ⊢
  exact Frame.avg_bound w.scale w.cx (fun y _ => e y)

theorem space (i : t∈Icc 0 1) (x y : ℝ) :
    dist (accum p F t x) (accum p F t y)≤height T M A*dist x y := by
  have f : Continuous (curve p F t) := w₁.family.joint.comp (continuous_const.prodMk continuous_id)
  have d := avg_cont f (scale K)
  rw [Real.dist_eq,accum,accum,prim_inc d,←Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (fun z _ => by rw [Real.norm_eq_abs];exact w₁.avg_bd i z)
    |>.trans_eq (by rw [Real.dist_eq])
end Coordinate

end

/-! ## Limits under arbitrary changes of the slice times -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {F U V X Y W Z : ℝ → ℝ → ℝ}

abbrev unitSeg := Icc (0:ℝ) 1
def Reads (R₁ : ℕ → ℝ → ℝ → ℝ) (H : ℝ → ℝ → ℝ) :=
  ∀ {j : ℕ → ℕ},Tendsto j atTop atTop → ∀ {σ : ℕ → ℝ} {s : ℝ}, s∈unitSeg →
    (∀ n,σ n∈unitSeg) → Tendsto σ atTop (𝓝 s) → ∀ x∈unitSeg,
    Tendsto (fun n => prim (R₁ (j n) (σ n)) x) atTop (𝓝 (H s x))

theorem read_limit {F₁ U₁ W₁ : ℕ → ℝ → ℝ → ℝ}
    (co : ∀ n,Coordinate (ps n) A (F₁ n) (U₁ n) (W₁ n))
    (l : Tendsto (fun n => scale (k₁ n)) atTop (𝓝 0)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ H,Reads (values ps F₁ ∘ j) H := by
  let g (n) := Function.uncurry (accum (ps n) (F₁ n))
  let L := rateCost T M A
  let B := height T M A
  have a₀ := (co 0).large
  have r₀ : 0≤L := (co 0).rate_nn
  have v₀ : 0≤B := by unfold B height;unfold L at r₀;linarith
  have u (n) (p : ℝ × ℝ) (i : p∈unitSeg ×ˢ unitSeg) : |g n p|≤B := by
    have t := (co n).space i.1 p.2 0
    rw [Real.dist_eq,show accum (ps n) (F₁ n) p.1 0=0 by simp [accum,prim],
      sub_zero,Real.dist_eq,sub_zero,abs_of_nonneg i.2.1] at t
    exact t.trans (mul_le_of_le_one_right v₀ i.2.2)
  have v : Compactness.Tight (unitSeg ×ˢ unitSeg) g := by
    intro e h
    refine ⟨e/(L+B+1),by positivity,Eventually.of_forall fun n p i q b m => ?_⟩
    let z := (p.1,q.2)
    apply (dist_triangle _ (g n z) _).trans_lt
    apply (add_le_add ((co n).space i.1 p.2 q.2) ((co n).time b.2 i.1 b.1)).trans_lt
    have f := mul_le_mul_of_nonneg_left
      (show dist p.1 q.1≤dist p q by rw [Prod.dist_eq];exact le_max_left _ _) r₀
    have d := mul_le_mul_of_nonneg_left
      (show dist p.2 q.2≤dist p q by rw [Prod.dist_eq];exact le_max_right _ _) v₀
    change B*_+L*_<_
    linarith only [f,d,(lt_div_iff₀ (by positivity : 0<L+B+1)).mp m,dist_nonneg (x:=p) (y:=q)]
  have c₀ (n) : ContinuousOn (g n) (unitSeg ×ˢ unitSeg) := (co n).lift_ct _
  obtain ⟨j,k,G,_,t⟩ := Compactness.subsequence (isCompact_Icc.prod isCompact_Icc) u c₀ v
  refine ⟨j,k,fun s x => G (s,x),?_⟩
  intro f d σ s i b m x w
  let z := j ∘ f
  have d' := k.tendsto_atTop.comp d
  have a : Tendsto (fun n => g (z n) (s,x)) atTop (𝓝 (G (s,x))) :=
    (t.tendsto_at (show (s,x)∈unitSeg ×ˢ unitSeg from ⟨i,w⟩)).comp d
  have e : Tendsto (fun n => scale (k₁ (z n))*A+L*dist (σ n) s) atTop (𝓝 0) := by
    simpa only [Function.comp_def,z,dist_self,mul_zero,zero_mul,add_zero] using
      ((l.comp d').mul_const A).add ((m.dist (tendsto_const_nhds (x:=s))).const_mul L)
  apply a.congr_dist
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) e
  rw [dist_comm]
  apply (dist_triangle _ (g (z n) (σ n,x)) _).trans
  apply add_le_add _ ((co (z n)).time w (b n) i)
  obtain ⟨_,r,j₁⟩ := (co (z n)).frame _ ((ps (z n)).within (b n))
  change dist (prim (F₁ (z n) ((ps (z n)).phys (σ n))) x)
    (prim (avg (scale (k₁ (z n))) (F₁ (z n) ((ps (z n)).phys (σ n)))) x)≤_
  rw [dist_comm,Real.dist_eq,j₁.curve,prim,prim,
    ←intervalIntegral.integral_sub ((avg_cont r.cx _).intervalIntegrable _ _)
      (r.cx.intervalIntegrable _ _)]
  exact (prim_abs ((avg_cont r.cx _).sub r.cx) w).trans (r.smooth_error r.scale)

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Axis.gauge
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Axis.account
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Axis.scale_estimate
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Axis.smooth_error
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Axis.variation_majorant
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Coordinate.time
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Coordinate.bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Coordinate.space
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.read_limit
