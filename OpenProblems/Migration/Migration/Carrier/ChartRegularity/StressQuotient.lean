import Migration.Carrier.ChartRegularity.MetricAngle

/-! # A complex logarithmic derivative and its exact conservation law -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace ChartRegularity

section
open MaterialPhase MaterialPhase.Chart
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F G H L : ℝ → ℝ → E} {f g : ℝ → ℝ → ℝ} {U V : ℝ → ℝ → ℂ}
variable {X : Correction.Fields} {t q x a b : ℝ} {j : ℕ}
variable {s y v r z : ℝ} {d : ℝ → ℝ}

def betaQ (X : Correction.Fields) (t q : ℝ) :=
  (massT X t q*X.m t q-X.I t q*massQ X t q)/X.m t q^2
def betaT (X : Correction.Fields) (t q : ℝ) :=
  (timeD X.I t q*X.m t q-X.I t q*massT X t q)/X.m t q^2
def tangentT (X : Correction.Fields) (t q : ℝ) := (timeD X.z t q:ℂ)*Complex.I
def stressT (X : Correction.Fields) (t q : ℝ) :=
  (metricT X t q:ℂ)*tangent X t q + (X.D t q:ℂ)*tangentT X t q
def advection (X : Correction.Fields) (t q : ℝ) := β X t q * gridQ X t q
def speed (X : Correction.Fields) (t q : ℝ) := advection X t q - gridT X t q

namespace Seed
variable (h : Seed X)
include h

theorem beta_first : First (β X) (betaT X) (betaQ X) := by
  refine ⟨fun _ b q => (h.time.I.time _ b q).div (h.mass_t _ b q) (h.mne _ b q),
    fun _ b q => (h.flux_q _ b q).div (h.mass_first.space _ b q) (h.mne _ b q),?_,?_⟩
  · exact ((h.time.I.dt.mul h.mass).sub (h.time.I.cont.mul h.mass_first.ct)).div
      (h.mass.pow 2) fun _ b q => pow_ne_zero _ (h.mne _ b q)
  exact ((h.mass_first.ct.mul h.mass).sub (h.time.I.cont.mul h.mass_first.cq)).div
    (h.mass.pow 2) fun _ b q => pow_ne_zero _ (h.mne _ b q)

theorem tangent_first : First (tangent X) (tangentT X) (second X) := by
  refine ⟨fun _ b q => ((h.time.z.time _ b q).ofReal_comp.mul_const Complex.I).const_add _,
    fun _ b q => h.tan_q b.le q,?_,?_⟩
  · exact h.time.z.dt.cast.mul (OnPast.const _)
  exact OnPast.cosine.cast.neg.add (h.time.zq.cont.cast.mul (OnPast.const _))

theorem stress_first : First (Chart.stress X) (stressT X) (stressQ X) :=
  ⟨fun _ b q => (h.metric_t _ b q).ofReal_comp.mul (h.tangent_first.time _ b q),
   fun _ b q => h.stress_q b.le q,
   (h.metric_first.ct.cast.mul h.tangent_first.cont).add (h.metric.cast.mul h.tangent_first.ct),
   (h.metric_first.cq.cast.mul h.tangent_first.cont).add (h.metric.cast.mul h.tangent_first.cq)⟩

theorem stress_ne : ∀ t<0, ∀ q, Chart.stress X t q≠0 :=
  fun _ b q => mul_ne_zero (Complex.ofReal_ne_zero.mpr (h.nonzero _ b q)) (h.tangent_ne b.le q)

theorem stress_period (b : t<0) : Function.Periodic (Chart.stress X t) (2*π) := by
  intro q
  rw [Chart.stress,Chart.stress,h.period_D b q,tangent,tangent,h.period_z b.le q,sin_add_two_pi]

theorem drift_cont : OnPast (advection X) := h.drift.mul h.grid_first.cq

theorem speed_cont : OnPast (speed X) := h.drift_cont.sub h.grid_first.ct

theorem speed_period (b : t<0) : Function.Periodic (speed X t) (2*π) := by
  intro q
  simp only [speed,advection,β,h.period_I b q,h.period_m b q,
    h.gridQ_period b q,h.gridT_periodic b q]

end Seed

end

/-! ## Recover the spatial derivative of velocity by commuting at finite order -/

section
open MaterialPhase MaterialPhase.Chart
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F G H L : ℝ → ℝ → E} {f g : ℝ → ℝ → ℝ} {U V : ℝ → ℝ → ℂ}
variable {X : Correction.Fields} {t q x a b : ℝ} {j : ℕ}
variable {s y v r z : ℝ} {d : ℝ → ℝ}

def accel (X : Correction.Fields) (t q : ℝ) := (timeD (timeD X.y) t q:ℂ)*Complex.I
def dilationT (X : Correction.Fields) (t : ℝ) := 2 * deriv X.a t

namespace Seed
variable (h : Seed X)
include h

theorem dilation_cont : OnPast (fun t _ => dilation X t) :=
  (OnPast.const 1).add ((OnPast.const 2).mul h.time.a.cont)

theorem dilation_time (b : t<0) : HasDerivAt (dilation X) (dilationT X t) t :=
  ((h.time.a.time _ b 0).const_mul 2).const_add _

theorem dilationT_cont : OnPast (fun t _ => dilationT X t) :=
  (OnPast.const 2).mul h.time.a.dt

theorem pos_time : DT (pos X) (velocity X) :=
  fun _ b q => (h.pos_t b.le q).hasDerivAt (Iic_mem_nhds b)

theorem velocity_eq (b : t<0) (q : ℝ) :
    (timeD X.y t q:ℂ)*Complex.I = velocity X t q := by
  apply (((h.time.y.time _ b q).ofReal_comp.mul_const Complex.I).const_add (cos q:ℂ)).unique
  exact h.pos_time _ b q

theorem pos_first : First (pos X) (velocity X) (tangent X) :=
  ⟨h.pos_time,fun _ b q => h.pos_q b.le q,
    (h.time.y.dt.cast.mul (OnPast.const Complex.I)).congr fun _ b q => h.velocity_eq b q,
    h.tangent_first.cont⟩

theorem velocity_first : First (velocity X) (accel X) (tangentT X) := by
  refine ⟨?_,exchange h.pos_time h.pos_first.space h.tangent_first.time
    h.tangent_first.cont h.tangent_first.ct,
    h.time.y.second.2.cast.mul (OnPast.const Complex.I),h.tangent_first.ct⟩
  intro t b q
  exact ((h.time.y.second.1 t b q).ofReal_comp.mul_const Complex.I).congr_of_eventuallyEq
    ((eventually_lt_nhds b).mono fun _ v => (h.velocity_eq v q).symm)

theorem pos_period (b : t<0) : Function.Periodic (pos X t) (2*π) :=
  (h.valid.2 _ b.le).2.2.2.choose_spec.period

theorem tangent_period (b : t<0) : Function.Periodic (tangent X t) (2*π) := by
  intro q
  rw [tangent,tangent,h.period_z b.le q,sin_add_two_pi]

theorem velocity_period (b : t<0) : Function.Periodic (velocity X t) (2*π) := by
  intro q
  exact (h.pos_time _ b _).unique ((h.pos_time _ b q).congr_of_eventuallyEq
    ((eventually_lt_nhds b).mono fun _ d => h.pos_period d q))

end Seed

end

/-! ## First derivatives of products and ratios -/

section
open MaterialPhase MaterialPhase.Chart
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F G H L : ℝ → ℝ → E} {f g : ℝ → ℝ → ℝ} {U V : ℝ → ℝ → ℂ}
variable {X : Correction.Fields} {t q x a b : ℝ} {j : ℕ}
variable {s y v r z : ℝ} {d : ℝ → ℝ}

namespace First
variable {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℝ K]
variable {u v w r s y : ℝ → ℝ → K}

theorem sub (p : First u v w) (q : First r s y) :
    First (fun t a => u t a - r t a) (fun t a => v t a - s t a) (fun t a => w t a - y t a) :=
  ⟨fun _ b x => (p.time _ b x).sub (q.time _ b x),
    fun _ b x => (p.space _ b x).sub (q.space _ b x),
    p.ct.sub q.ct,p.cq.sub q.cq⟩

theorem mul (p : First u v w) (q : First r s y) :
    First (fun t a => u t a * r t a)
      (fun t a => v t a * r t a + u t a * s t a)
      (fun t a => w t a * r t a + u t a * y t a) :=
  ⟨fun _ b x => (p.time _ b x).mul (q.time _ b x),
    fun _ b x => (p.space _ b x).mul (q.space _ b x),
    (p.ct.mul q.cont).add (p.cont.mul q.ct),(p.cq.mul q.cont).add (p.cont.mul q.cq)⟩

theorem div (p : First u v w) (q : First r s y) (n : ∀ t<0, ∀ a, r t a≠0) :
    First (fun t a => u t a / r t a)
      (fun t a => (v t a * r t a - u t a * s t a) / r t a^2)
      (fun t a => (w t a * r t a - u t a * y t a) / r t a^2) :=
  ⟨fun _ b x => (p.time _ b x).div (q.time _ b x) (n _ b x),
    fun _ b x => (p.space _ b x).div (q.space _ b x) (n _ b x),
    ((p.ct.mul q.cont).sub (p.cont.mul q.ct)).div (q.cont.pow 2)
      (fun _ b x => pow_ne_zero _ (n _ b x)),
    ((p.cq.mul q.cont).sub (p.cont.mul q.cq)).div (q.cont.pow 2)
      (fun _ b x => pow_ne_zero _ (n _ b x))⟩

theorem cast {r : ℝ → ℝ → ℝ} (p : First f g r) :
    First (fun t q => (f t q:ℂ)) (fun t q => (g t q:ℂ)) (fun t q => (r t q:ℂ)) :=
  ⟨fun _ b x => (p.time _ b x).ofReal_comp,fun _ b x => (p.space _ b x).ofReal_comp,
    p.ct.cast,p.cq.cast⟩

theorem scalar {f g : ℝ → ℝ} (a : ∀ t<0, HasDerivAt f (g t) t)
    (c : OnPast (fun t _ => g t)) :
    First (fun t _ => f t) (fun t _ => g t) (fun _ _ => 0) :=
  ⟨fun _ b _ => a _ b,fun t _ q => hasDerivAt_const q (f t),c,OnPast.const _⟩

end First

end

/-! ## The logarithmic derivative of the nonvanishing stress without any branch choice -/

section
open MaterialPhase MaterialPhase.Chart
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F G H L : ℝ → ℝ → E} {f g : ℝ → ℝ → ℝ} {U V : ℝ → ℝ → ℂ}
variable {X : Correction.Fields} {t q x a b : ℝ} {j : ℕ}
variable {s y v r z : ℝ} {d : ℝ → ℝ}

def partialT (F : ℝ → ℝ → E) (t q : ℝ) := deriv (fun v => F v q) t
def partialQ (F : ℝ → ℝ → E) (t q : ℝ) := deriv (F t) q

theorem First.canonical (p : First F G H) : First F (partialT F) (partialQ F) :=
  ⟨fun _ b q => (p.time _ b q).differentiableAt.hasDerivAt,
    fun _ b q => (p.space _ b q).differentiableAt.hasDerivAt,
    p.ct.congr fun _ b q => (p.time _ b q).deriv.symm,
    p.cq.congr fun _ b q => (p.space _ b q).deriv.symm⟩

def logSlope (X : Correction.Fields) (t q : ℝ) :=
  ((β X t q:ℂ)*tangent X t q - velocity X t q - (dilation X t:ℂ)*pos X t q) /
    ((factor X t:ℂ)*Chart.stress X t q)

def logRate (X : Correction.Fields) (t q : ℝ) :=
  stressT X t q / Chart.stress X t q

def slopeX (X : Correction.Fields) (t q : ℝ) :=
  partialQ (logSlope X) t q / (gridQ X t q:ℂ)

namespace Seed
variable (h : Seed X)
include h

theorem slope_first :
    First (logSlope X) (partialT (logSlope X)) (partialQ (logSlope X)) :=
  let f := First.scalar (fun _ b => h.factor_t b) h.cFactorT
  let d := First.scalar (fun _ b => h.dilation_time b) h.dilationT_cont
  ((((h.beta_first.cast.mul h.tangent_first).sub h.velocity_first).sub (d.cast.mul h.pos_first)).div
    (f.cast.mul h.stress_first) (fun _ b q =>
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (h.factor_pos b).ne') (h.stress_ne _ b q))).canonical

theorem slope_period (b : t<0) : Function.Periodic (logSlope X t) (2*π) := by
  intro q
  simp only [logSlope,β,h.period_I b q,h.period_m b q,h.tangent_period b q,
    h.velocity_period b q,h.pos_period b q,h.stress_period b q]

theorem slopeX_cont : OnPast (slopeX X) :=
  h.slope_first.cq.div h.grid_first.cq.cast fun _ b q =>
    Complex.ofReal_ne_zero.mpr (h.grid_pos b q).ne'

theorem slope_dx : DX X (logSlope X) (slopeX X) := by
  intro t b q
  apply (h.slope_first.space _ b q).congr_deriv
  dsimp only
  rw [slopeX,Complex.real_smul,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (h.grid_pos b q).ne')]

theorem rate_cont : OnPast (logRate X) :=
  h.stress_first.ct.div h.stress_first.cont h.stress_ne

theorem stress_t_eq (b : t<0) (q : ℝ) :
    stressT X t q = logRate X t q * Chart.stress X t q :=
  (div_mul_cancel₀ _ (h.stress_ne _ b q)).symm

theorem stress_q_eq (b : t<0) (q : ℝ) :
    stressQ X t q = (gridQ X t q:ℂ) * (logSlope X t q * Chart.stress X t q) := by
  have y := h.vector_law b.le q
  have u : (X.D t q:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (h.nonzero _ b q)
  have l : (factor X t:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (h.factor_pos b).ne'
  have d := h.stress_ne _ b q
  rw [logSlope,gridQ,invD,Complex.ofReal_mul,Complex.ofReal_inv]
  field_simp
  linear_combination y

theorem stress_dx :
    DX X (Chart.stress X) (fun t q => logSlope X t q * Chart.stress X t q) := by
  intro t b q
  apply (h.stress_q b.le q).congr_deriv
  dsimp only
  rw [Complex.real_smul,h.stress_q_eq b]

end Seed

end

/-! ## Commuting the normalized logarithmic derivatives -/

section
open MaterialPhase MaterialPhase.Chart
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F G H L : ℝ → ℝ → E} {f g : ℝ → ℝ → ℝ} {U V : ℝ → ℝ → ℂ}
variable {X : Correction.Fields} {t q x a b : ℝ} {j : ℕ}
variable {s y v r z : ℝ} {d : ℝ → ℝ}

theorem commute_ratio {A B C : ℝ → ℝ → ℂ}
    (t : DT U (fun v y => B v y*U v y)) (q : DQ U (fun v y => A v y*U v y))
    (p : DT A C) (u : OnPast U) (a : OnPast A) (b : OnPast B) (c : OnPast C)
    (e : ∀ v<0, ∀ y, U v y≠0) : DQ B C := by
  have dt : DT (fun s y => A s y*U s y)
      (fun s y => C s y*U s y + A s y*(B s y*U s y)) :=
    fun _ l y => (p _ l y).mul (t _ l y)
  have r := exchange t q dt (a.mul u) ((c.mul u).add (a.mul (b.mul u)))
  intro s l y
  have d := (r s l y).div (q s l y) (e s l y)
  refine (d.congr_deriv ?_).congr_of_eventuallyEq ?_
  swap
  · exact Eventually.of_forall fun z => (mul_div_cancel_right₀ _ (e s l z)).symm
  · dsimp only
    have := e s l y
    field_simp
    ring

def ratio (X : Correction.Fields) := pull X (logSlope X)
def ratioX (X : Correction.Fields) := pull X (slopeX X)
def ratioT (X : Correction.Fields) :=
  pull X (fun t q => partialT (logSlope X) t q-gridT X t q • slopeX X t q)
def ratioFlux (X : Correction.Fields) :=
  pull X (fun t q => logRate X t q-(gridT X t q:ℂ)*logSlope X t q)

namespace Seed
variable (h : Seed X)
include h

theorem ratio_first : First (ratio X) (ratioT X) (ratioX X) :=
  ⟨h.dt_pull h.slope_first.time h.slope_dx h.slope_first.ct h.slopeX_cont,
    h.dx_pull h.slope_dx,
    h.pull_cont (h.slope_first.ct.sub fun _ b q => (h.grid_first.ct _ b q).smul
      (h.slopeX_cont _ b q)),h.pull_cont h.slopeX_cont⟩

theorem ratio_period (b : t<0) : Function.Periodic (ratio X t) (2*π) :=
  h.pull_periodic b (h.slope_period b)

theorem flux_cont : OnPast (ratioFlux X) :=
  h.pull_cont (h.rate_cont.sub (h.grid_first.ct.cast.mul h.slope_first.cont))

theorem ratio_conservation : DQ (ratioFlux X) (ratioT X) := by
  let W := pull X (Chart.stress X)
  have y : DT W (fun t q => ratioFlux X t q*W t q) := by
    have d := h.dt_pull h.stress_first.time h.stress_dx h.stress_first.ct
      (h.slope_first.cont.mul h.stress_first.cont)
    intro t b q
    apply (d _ b q).congr_deriv
    dsimp only [W,ratioFlux,pull]
    rw [h.stress_t_eq b,Complex.real_smul]
    ring
  exact commute_ratio (A:=ratio X) y (h.dx_pull h.stress_dx) h.ratio_first.time
    (h.pull_cont h.stress_first.cont) h.ratio_first.cont h.flux_cont
    h.ratio_first.ct (fun _ b _ => h.stress_ne _ b _)

end Seed

end

end ChartRegularity

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.beta_first
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.stress_first
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.stress_ne
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.speed_period
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.velocity_first
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.velocity_period
#print axioms MigrationGeometry.Carrier.ChartRegularity.First.div
#print axioms MigrationGeometry.Carrier.ChartRegularity.First.cast
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.slope_first
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.slope_dx
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.stress_dx
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.stress_q_eq
#print axioms MigrationGeometry.Carrier.ChartRegularity.commute_ratio
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.ratio_first
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.ratio_conservation
