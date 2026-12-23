import Migration.Carrier.MaterialPhase.MaterialRate

/-! # The conserved material period from mixed partials on the open past -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MaterialPhase

section
open Correction SlowHeat
variable {X : Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}
open Chart Modulation
variable {U V : ℝ → ℝ → ℝ}

def SmoothPast (U : ℝ → ℝ → ℝ) :=
  ∀ t<0, ∀ q, ContDiffAt ℝ ∞ (Function.uncurry U) (t,q)

theorem SmoothPast.spatial (h : SmoothPast U) :
    SmoothPast (fun t => deriv (U t)) := by
  intro t b q
  have l : ContDiffAt ℝ ∞ (Function.uncurry (fun w : ℝ × ℝ => U w.1)) ((t,q),q) :=
    (h t b q).comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.2)) ((t,q),q)
      ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  exact (l.fderiv (g:=Prod.snd) (m:=∞) contDiffAt_snd (by simp)).clm_apply
    (contDiffAt_const (c:=(1:ℝ)))

theorem SmoothPast.time (h : SmoothPast U) (b : t<0) (q : ℝ) :
    ContDiffAt ℝ ∞ (fun u => U u q) t :=
  (h _ b q).comp (f:=fun u => (u,q)) _ (contDiffAt_id.prodMk contDiffAt_const)

theorem SmoothPast.angle (h : SmoothPast U) (b : t<0) :
    ContDiff ℝ ∞ (U t) :=
  contDiff_iff_contDiffAt.mpr fun q =>
    (h _ b q).comp (f:=fun x => (t,x)) _ (contDiffAt_const.prodMk contDiffAt_id)

structure Interior (X : Fields) : Prop extends Sound X where
  height : SmoothPast X.y
  strain_smooth : SmoothPast X.b
  current : SmoothPast X.I
  strain_period : ∀ t<0, Function.Periodic (X.b t) (2*π)
  current_period : ∀ t<0, Function.Periodic (X.I t) (2*π)

namespace Interior
variable (h : Interior X)
include h

theorem z_smooth : SmoothPast X.z := by
  intro t b q
  apply (h.height.spatial t b q).congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto (t,q)).eventually (gt_mem_nhds b)] with w hw
  exact (h.laws.slope _ (le_of_lt hw) w.2).deriv.symm

theorem m_smooth : SmoothPast X.m := by
  intro t b q
  have p : 0<1+2*X.b t q := by linarith [(h.valid.2 t b.le).2.2.1 q]
  exact ((contDiffAt_const.add (contDiffAt_const.mul
    (h.strain_smooth _ b q))).sqrt p.ne').mul
    (((contDiff_sin.contDiffAt.comp (t,q) contDiffAt_snd).pow 2).add
      ((h.z_smooth _ b q).pow 2))

theorem m_t (b : t<0) (q : ℝ) :
    HasDerivAt (fun u => X.m u q) (deriv (X.I t) q) t :=
  (h.laws.mass _ b.le q).hasDerivAt (Iic_mem_nhds b)

theorem α_smooth (b : t<0) : ContDiffAt ℝ ∞ (dilation X) t := by
  have d : ContDiffAt ℝ ∞ (fun u => 1+2*X.b u 0) t :=
    contDiffAt_const.add (contDiffAt_const.mul (h.strain_smooth.time b 0))
  apply d.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds b] with y hy
  rw [dilation,h.laws.trace _ (le_of_lt hy)]

end Interior

end

/-! ## Smooth primitives on the open past by changing the time parameter -/

section
open Correction SlowHeat
variable {X : Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}
open Chart Modulation
variable {U V : ℝ → ℝ → ℝ}

/-- The change of variables t = -exp s is only used to prove smooth dependence. -/
def liftPast (U : ℝ → ℝ → ℝ) (w : ℝ × ℝ) := U (-exp w.1) w.2

theorem SmoothPast.lift (h : SmoothPast U) : ContDiff ℝ ∞ (liftPast U) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (h _ (neg_lt_zero.mpr (exp_pos x.1)) x.2).comp
    (f:=fun z : ℝ × ℝ => (-exp z.1,z.2)) x (by fun_prop)

def anti (U : ℝ → ℝ → ℝ) (t q : ℝ) := ∫ u in (0:ℝ)..q, U t u

theorem smooth_anti {W : ℝ × ℝ → ℝ} (s : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (fun x : ℝ × ℝ => ∫ u in (0:ℝ)..x.2, W (x.1,u)) := by
  let K (p : (ℝ × ℝ) × ℝ) := W (p.1.1,p.1.2*p.2)
  have k : ContDiff ℝ ∞ K := s.comp (by fun_prop :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.1.2*p.2)))
  convert contDiff_snd.mul (Evolution.unitAvg_smooth k) using 1 <;> try rfl
  funext x
  rw [Evolution.unitAvg_interval]
  by_cases e : x.2=0
  · simp [e]
  have a := intervalIntegral.integral_comp_mul_left (a:=0) (b:=1)
    (fun u => W (x.1,u)) e
  rw [mul_zero,mul_one,smul_eq_mul] at a
  unfold K
  rw [a,mul_inv_cancel_left₀ e]

theorem SmoothPast.anti (h : SmoothPast U) : SmoothPast (MaterialPhase.anti U) := by
  intro t b q
  have r : -t≠0 := by linarith
  let L (x : ℝ × ℝ) := (log (-x.1),x.2)
  have s : ContDiffAt ℝ ∞ L (t,q) :=
    ((contDiffAt_fst.neg).log r).prodMk contDiffAt_snd
  apply ((smooth_anti h.lift).contDiffAt.comp (t,q) s).congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto (t,q)).eventually (gt_mem_nhds b)] with v hv
  have p : 0 < -v.1 := neg_pos.mpr hv
  simp only [Function.comp_apply,Function.uncurry,L,liftPast,
    MaterialPhase.anti,exp_log p,neg_neg]

theorem SmoothPast.anti_q (h : SmoothPast U) (b : t<0) (q : ℝ) :
    HasDerivAt (MaterialPhase.anti U t) (U t q) q := by
  have k := (h.angle b).continuous
  exact intervalIntegral.integral_hasDerivAt_right (k.intervalIntegrable _ _)
    (k.stronglyMeasurableAtFilter _ _) k.continuousAt

end

/-! ## Exchange of the two partial derivatives inside the smooth past -/

section
open Correction SlowHeat
variable {X : Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}
open Chart Modulation
variable {U V : ℝ → ℝ → ℝ}

theorem partial_t {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : ℝ × ℝ → E} (h : DifferentiableAt ℝ W (t,q)) :
    HasDerivAt (fun u => W (u,q)) (fderiv ℝ W (t,q) (1,0)) t :=
  h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t q))

theorem partial_q {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : ℝ × ℝ → E} (h : DifferentiableAt ℝ W (t,q)) :
    HasDerivAt (fun u => W (t,u)) (fderiv ℝ W (t,q) (0,1)) q :=
  h.hasFDerivAt.comp_hasDerivAt q ((hasDerivAt_const q t).prodMk (hasDerivAt_id' q))

theorem mixed (h : SmoothPast U) (b : t<0) (q : ℝ) :
    HasDerivAt (fun y => deriv (fun v => U v y) t)
      (deriv (fun v => deriv (U v) q) t) q := by
  let W := Function.uncurry U
  let L := fderiv ℝ W
  have z : DifferentiableAt ℝ L (t,q) :=
    ((h t b q).fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have g {f : ℝ → (ℝ × ℝ →L[ℝ] ℝ)} {x : ℝ} {d : ℝ × ℝ →L[ℝ] ℝ}
      (a : HasDerivAt f d x) (w : ℝ × ℝ) : HasDerivAt (fun y => f y w) (d w) x := by
    simpa only [map_zero,add_zero] using a.clm_apply (hasDerivAt_const x w)
  have r : (fun y => deriv (fun v => U v y) t) = fun y => L (t,y) (1,0) :=
    funext fun y => (partial_t ((h _ b y).differentiableAt (by simp))).deriv
  have s : (fun v => deriv (U v) q) =ᶠ[𝓝 t] fun v => L (v,q) (0,1) := by
    filter_upwards [gt_mem_nhds b] with v hv
    exact (partial_q ((h v hv q).differentiableAt (by simp))).deriv
  rw [r,s.deriv_eq,(g (partial_t z) (0,1)).deriv]
  apply (g (partial_q z) (1,0)).congr_deriv
  exact ((h t b q).isSymmSndFDerivAt (by
    simpa using (WithTop.coe_le_coe.mpr le_top : ((2:ℕ):WithTop ℕ∞)≤∞))).eq _ _

end

/-! ## Conservation of each translated full-period mass by the flux law -/

section
open Correction SlowHeat
variable {X : Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}
open Chart Modulation
variable {U V : ℝ → ℝ → ℝ}

namespace Interior
variable (h : Interior X)
include h

theorem anti_t (b : t<0) (q : ℝ) :
    HasDerivAt (fun v => anti X.m v q) (X.I t q - X.I t 0) t := by
  let g (y : ℝ) := deriv (fun v => anti X.m v y) t
  have d (y : ℝ) : HasDerivAt g (deriv (X.I t) y) y := by
    apply (mixed h.m_smooth.anti b y).congr_deriv
    have a : (fun v => deriv (anti X.m v) y) =ᶠ[𝓝 t] fun v => X.m v y := by
      filter_upwards [gt_mem_nhds b] with v hv
      exact (h.m_smooth.anti_q hv y).deriv
    rw [a.deriv_eq,(h.m_t b y).deriv]
  have i (y : ℝ) : HasDerivAt (g - X.I t) 0 y := by
    simpa only [sub_self] using (d y).sub (h.laws.current t b.le y).hasDerivAt
  have k := is_const_of_deriv_eq_zero (fun y => (i y).differentiableAt)
    (fun y => (i y).deriv) q 0
  have r : g 0=0 := by simp [g,anti]
  apply ((h.m_smooth.anti.time b q).differentiableAt (by simp)).hasDerivAt.congr_deriv
  change g q = _
  simp only [Pi.sub_apply,r] at k
  linarith

theorem y_period (b : t<0) : Function.Periodic (X.y t) (2*π) := by
  obtain ⟨_,w⟩ := (h.valid.2 t b.le).2.2.2
  exact fun a => (oval_eq (w.period a)).2

theorem z_period (b : t<0) : Function.Periodic (X.z t) (2*π) := by
  have c := h.y_period b
  rw [show X.z t = deriv (X.y t) from (funext fun x => (h.laws.slope _ b.le x).deriv).symm]
  intro x
  rw [←deriv_comp_add_const,show (fun y => X.y t (y + 2*π)) = X.y t from funext c]

theorem m_period (b : t<0) : Function.Periodic (X.m t) (2*π) := by
  intro x
  rw [Fields.m,Fields.m,Fields.D,Fields.D,h.strain_period _ b,sin_add_two_pi,h.z_period b x]

theorem period (b : t<0) (q : ℝ) :
    anti X.m t (q+2*π) - anti X.m t q = anti X.m (-1) (2*π) := by
  let f (u : ℝ) := anti X.m u (q+2*π) - anti X.m u q
  have r (s : ℝ) (e : s<0) : HasDerivAt f 0 s := by
    apply ((h.anti_t e _).sub (h.anti_t e _)).congr_deriv
    rw [h.current_period s e q,sub_self]
  have y := isOpen_Iio.is_const_of_deriv_eq_zero isPreconnected_Iio
    (fun s (e : s<0) => (r s e).differentiableAt.differentiableWithinAt)
    (fun s (e : s<0) => (r s e).deriv) (show t∈Iio (0:ℝ) from b)
    (show (-1:ℝ) ∈ Iio 0 by norm_num)
  have z := h.m_period (by norm_num : (-1:ℝ)<0)
  change f t = _
  rw [y]
  unfold f anti
  rw [intervalIntegral.integral_interval_sub_left (h.m_cont (by norm_num : (-1:ℝ)≤0) |>.intervalIntegrable _ _)
    ((h.m_cont (by norm_num : (-1:ℝ)≤0)).intervalIntegrable _ _)]
  simpa only [zero_add] using z.intervalIntegral_add_eq q 0

end Interior

end

end MaterialPhase

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MaterialPhase.Interior.m_smooth
#print axioms MigrationGeometry.Carrier.MaterialPhase.Interior.m_t
#print axioms MigrationGeometry.Carrier.MaterialPhase.SmoothPast.anti
#print axioms MigrationGeometry.Carrier.MaterialPhase.SmoothPast.anti_q
#print axioms MigrationGeometry.Carrier.MaterialPhase.mixed
#print axioms MigrationGeometry.Carrier.MaterialPhase.Interior.anti_t
#print axioms MigrationGeometry.Carrier.MaterialPhase.Interior.period
