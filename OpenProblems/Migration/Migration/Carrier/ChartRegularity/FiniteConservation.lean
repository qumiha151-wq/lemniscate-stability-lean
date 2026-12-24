import Migration.Carrier.ChartRegularity.InitialRegularity

/-! # Partial derivatives and conservation for a finite-regularity chart -/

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

/-- Joint continuity and the two partial derivatives on the open past. -/
def OnPast (F : ℝ → ℝ → E) := ∀ t<0, ∀ q, ContinuousAt (Function.uncurry F) (t,q)
def DT (F G : ℝ → ℝ → E) := ∀ t<0, ∀ q, HasDerivAt (fun v => F v q) (G t q) t
def DQ (F G : ℝ → ℝ → E) := ∀ t<0, ∀ q, HasDerivAt (F t) (G t q) q

def past : Set (ℝ × ℝ) := Iio (0:ℝ) ×ˢ univ

theorem open_past : IsOpen past := isOpen_Iio.prod isOpen_univ

omit [NormedSpace ℝ E] in
theorem OnPast.cont (h : OnPast F) : ContinuousOn (Function.uncurry F) past :=
  fun z e => (h z.1 e.1 z.2).continuousWithinAt

omit [NormedSpace ℝ E] in
theorem OnPast.slice (h : OnPast F) (b : t<0) : Continuous (F t) :=
  continuous_iff_continuousAt.mpr fun q => (h t b q).comp (x:=q)
    (f:=fun v => (t,v)) (continuousAt_const.prodMk continuousAt_id)

omit [NormedSpace ℝ E] in
theorem OnPast.compose (h : OnPast F) (v : OnPast g) : OnPast (fun t x => F t (g t x)) :=
  fun t b x => (h t b (g t x)).comp (x:=(t,x))
    (f:=fun z : ℝ × ℝ => (z.1,g z.1 z.2)) (continuousAt_fst.prodMk (v t b x))

omit [NormedSpace ℝ E] in
theorem OnPast.congr (h : OnPast F) (e : ∀ t<0, ∀ q, F t q=G t q) : OnPast G := by
  intro t b q
  apply (h t b q).congr_of_eventuallyEq
  filter_upwards [open_past.mem_nhds (show (t,q)∈past from ⟨b,mem_univ _⟩)] with z w
  exact (e _ w.1 _).symm

theorem closed_on (h : Closed f) : OnPast f := by
  intro t b q
  exact h.continuousAt (prod_mem_nhds (Iic_mem_nhds b) univ_mem)

theorem PastTime.cont (h : PastTime j f) : OnPast f := closed_on h.closed

theorem PastTime.time (h : PastTime (j+1) f) : DT f (timeD f) := fun _ b => h.deriv b

theorem PastTime.dt (h : PastTime (j+1) f) : OnPast (timeD f) := by
  obtain ⟨g,c,u⟩ := h.diff
  exact (PastTime.of_class c).cont.congr fun t b q => (u _ b q).symm

end

/-! ## Total and transported derivatives from the two continuous partials -/

section
open MaterialPhase MaterialPhase.Chart
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F G H L : ℝ → ℝ → E} {f g : ℝ → ℝ → ℝ} {U V : ℝ → ℝ → ℂ}
variable {X : Correction.Fields} {t q x a b : ℝ} {j : ℕ}

structure First (F G H : ℝ → ℝ → E) : Prop where
  time : DT F G
  space : DQ F H
  ct : OnPast G
  cq : OnPast H

namespace First

theorem smooth (d : First F G H) (b : t<0) (q : ℝ) :
    ContDiffAt ℝ 1 (Function.uncurry F) (t,q) := by
  have h : ContDiffOn ℝ (↑(0+1:ℕ)) (Function.uncurry F) past :=
    Departure.Strip.joint_step (u:=Function.uncurry G) (v:=Function.uncurry H)
      open_past (fun z a => d.time _ a.1 z.2) (fun z a => d.space _ a.1 z.2)
      (by simpa using d.ct.cont) (by simpa using d.cq.cont)
  simpa using h.contDiffAt (open_past.mem_nhds (show (t,q)∈past from ⟨b,mem_univ _⟩))

theorem cont (d : First F G H) : OnPast F := fun _ b q => (d.smooth b q).continuousAt

theorem transport (d : First F G H) (b : t<0) {u : ℝ → ℝ} (a : HasDerivAt u x t) :
    HasDerivAt (fun v => F v (u v)) (G t (u t)+x • H t (u t)) t := by
  have v := (d.smooth b (u t)).differentiableAt (by simp)
  apply (v.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk a)).congr_deriv
  rw [MaterialPhase.total v (d.time _ b _) (d.space _ b _)]
  simp

end First

theorem PastTime.second (h : PastTime (j+2) f) :
    DT (timeD f) (timeD (timeD f)) ∧ OnPast (timeD (timeD f)) := by
  obtain ⟨g,u,e⟩ := h.diff
  have d (t : ℝ) (b : t<0) (q : ℝ) : HasDerivAt (fun v => timeD f v q) (timeD g t q) t :=
    (u.deriv t q).congr_of_eventuallyEq ((eventually_lt_nhds b).mono fun _ m => e _ m q)
  exact ⟨fun _ b q => (d _ b q).differentiableAt.hasDerivAt,
    (PastTime.of_class u.step).cont.congr fun _ b q => (d _ b q).deriv.symm⟩

theorem local_restriction (b : t<0) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ v, ρ v<0) ∧ ρ =ᶠ[𝓝 t] id := by
  obtain ⟨u,v,ρ,p,l,h,r,e⟩ :=
    Smoothing.local_time (show t∈Ioo (t-1) 0 from ⟨by linarith,b⟩)
  exact ⟨ρ,h,fun x => (r x).2,Eventually.mono (Icc_mem_nhds p l) e⟩

omit [NormedSpace ℝ E] in
theorem OnPast.restrict (h : OnPast F) {ρ : ℝ → ℝ}
    (c : Continuous ρ) (s : ∀ v, ρ v<0) :
    Continuous (fun z : ℝ × ℝ => F (ρ z.1) z.2) :=
  continuous_iff_continuousAt.mpr fun z => (h _ (s z.1) z.2).comp (x:=z)
    (f:=fun y : ℝ × ℝ => (ρ y.1,y.2))
    (((c.comp continuous_fst).prodMk continuous_snd).continuousAt)

end

/-! ## Primitives and commutation with only one known mixed derivative -/

section
open MaterialPhase MaterialPhase.Chart
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F G H L : ℝ → ℝ → E} {f g : ℝ → ℝ → ℝ} {U V : ℝ → ℝ → ℂ}
variable {X : Correction.Fields} {t q x a b : ℝ} {j : ℕ}

def primitive (F : ℝ → ℝ → E) (t q : ℝ) := ∫ y in (0:ℝ)..q, F t y

theorem OnPast.primitive (h : OnPast F) : OnPast (ChartRegularity.primitive F) := by
  intro t b q
  obtain ⟨ρ,c,r,e⟩ := local_restriction b
  have i : Continuous (fun z : ℝ × ℝ => ∫ y in (0:ℝ)..z.2, F (ρ z.1) y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f:=fun z : ℝ × ℝ => F (ρ z.1))
      ((h.restrict c.continuous r).comp (f:=fun z : (ℝ × ℝ) × ℝ => (z.1.1,z.2))
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) continuous_snd
  apply i.continuousAt.congr_of_eventuallyEq
  filter_upwards [(continuousAt_fst (p:=(t,q))).eventually e] with z u
  change (∫ y in (0:ℝ)..z.2, F z.1 y) = _
  rw [show ρ z.1=z.1 from u]

variable [CompleteSpace E]

theorem primitive_q (h : OnPast F) : DQ (primitive F) F :=
  fun _ b q => ((h.slice b).integral_hasStrictDerivAt 0 q).hasDerivAt

omit [CompleteSpace E] in
theorem primitive_t (h : OnPast F) (g : OnPast G) (d : DT F G) :
    DT (primitive F) (primitive G) := by
  intro t b q
  obtain ⟨ρ,c,r,e⟩ := local_restriction b
  have w := c.continuous
  have z : Continuous (fun p : ℝ × ℝ => deriv ρ p.1 • G (ρ p.1) p.2) :=
    ((c.continuous_deriv (by simp)).comp continuous_fst).smul (g.restrict w r)
  have a := Evolution.fixed_deriv (h.restrict w r) z
    (fun t q => (d _ (r t) q).scomp _ ((c.differentiable (by simp) t).hasDerivAt)) 0 q t
  dsimp only at a
  rw [e.eq_of_nhds,e.deriv_eq,deriv_id] at a
  simp only [id_eq,one_smul] at a
  exact a.congr_of_eventuallyEq (e.mono fun _ u => congrArg (fun w => primitive F w q) u.symm)

theorem primitive_first (h : OnPast F) (g : OnPast G) (d : DT F G) :
    First (primitive F) (primitive G) F :=
  ⟨primitive_t h g d,primitive_q h,g.primitive,h⟩

theorem exchange (u : DT F G) (d : DQ F H) (e : DT H L)
    (a : OnPast H) (b : OnPast L) : DQ G L := by
  have eq (t : ℝ) (v : t<0) (q : ℝ) : F t q=primitive H t q+F t 0 := by
    rw [primitive,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => d _ v y) ((a.slice v).intervalIntegrable _ _),sub_add_cancel]
  intro t v q
  have l : G t = fun q => primitive L t q + G t 0 := by
    funext y
    apply (u _ v y).unique
    exact ((primitive_t a b e t v y).add (u t v 0)).congr_of_eventuallyEq
      ((eventually_lt_nhds v).mono fun _ i => eq _ i y)
  rw [l]
  exact (primitive_q b _ v q).add_const _

end

/-! ## Joint continuity operations for real and complex fields -/

section
open MaterialPhase MaterialPhase.Chart
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F G H L : ℝ → ℝ → E} {f g : ℝ → ℝ → ℝ} {U V : ℝ → ℝ → ℂ}
variable {X : Correction.Fields} {t q x a b : ℝ} {j : ℕ}

namespace OnPast
omit [NormedSpace ℝ E] in
theorem const (c : E) : OnPast (fun _ _ => c) := fun _ _ _ => continuousAt_const

omit [NormedSpace ℝ E] in
theorem angle {d : ℝ → E} (h : Continuous d) : OnPast (fun _ => d) :=
  fun _ _ _ => (h.comp continuous_snd).continuousAt

omit [NormedSpace ℝ E] in
theorem pin (h : OnPast F) (x : ℝ) : OnPast (fun t _ => F t x) :=
  h.compose (const x)

omit [NormedSpace ℝ E] in
theorem add (h : OnPast F) (k : OnPast G) : OnPast (fun t q => F t q+G t q) :=
  fun _ b q => (h _ b q).add (k _ b q)

omit [NormedSpace ℝ E] in
theorem sub (h : OnPast F) (k : OnPast G) : OnPast (fun t q => F t q-G t q) :=
  fun _ b q => (h _ b q).sub (k _ b q)

omit [NormedSpace ℝ E] in
theorem neg (h : OnPast F) : OnPast (fun t q => -F t q) := fun _ b q => (h _ b q).neg

variable {K : Type} [NontriviallyNormedField K] {A B : ℝ → ℝ → K}

theorem mul (h : OnPast A) (k : OnPast B) : OnPast (fun t q => A t q*B t q) :=
  fun _ b q => (h _ b q).mul (k _ b q)

theorem pow (h : OnPast A) (i : ℕ) : OnPast (fun t q => A t q^i) :=
  fun _ b q => (h _ b q).pow i

theorem inv (h : OnPast A) (p : ∀ t<0, ∀ q, A t q≠0) :
    OnPast (fun t q => (A t q)⁻¹) := fun _ b q => (h _ b q).inv₀ (p _ b q)

theorem div (h : OnPast A) (k : OnPast B) (p : ∀ t<0, ∀ q, B t q≠0) :
    OnPast (fun t q => A t q / B t q) := fun _ b q => (h _ b q).div (k _ b q) (p _ b q)

theorem sqrt (h : OnPast f) : OnPast (fun t q => √(f t q)) := fun _ b q => (h _ b q).sqrt
theorem cast (h : OnPast f) : OnPast (fun t q => (f t q:ℂ)) :=
  fun _ b q => Complex.continuous_ofReal.continuousAt.comp (h _ b q)
theorem re (h : OnPast U) : OnPast (fun t q => (U t q).re) :=
  fun _ b q => Complex.continuous_re.continuousAt.comp (h _ b q)
theorem im (h : OnPast U) : OnPast (fun t q => (U t q).im) :=
  fun _ b q => Complex.continuous_im.continuousAt.comp (h _ b q)
theorem conjugate (h : OnPast U) : OnPast (fun t q => conj (U t q)) :=
  fun _ b q => (h _ b q).star

theorem sine : OnPast (fun _ => sin) := angle continuous_sin
theorem cosine : OnPast (fun _ => cos) := angle continuous_cos

end OnPast

end

/-! ## The two continuous derivatives of density and metric -/

section
open MaterialPhase MaterialPhase.Chart
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F G H L : ℝ → ℝ → E} {f g : ℝ → ℝ → ℝ} {U V : ℝ → ℝ → ℂ}
variable {X : Correction.Fields} {t q x a b : ℝ} {j : ℕ}

def metricT (X : Correction.Fields) (t q : ℝ) := timeD X.b t q / X.D t q
def metricQ (X : Correction.Fields) (t q : ℝ) := bq X t q / X.D t q
def massT (X : Correction.Fields) (t q : ℝ) :=
  metricT X t q * (sin q^2 + X.z t q^2) + X.D t q * (2*X.z t q*timeD X.z t q)
def massQ (X : Correction.Fields) (t q : ℝ) :=
  metricQ X t q * (sin q^2 + X.z t q^2) +
    X.D t q * (2*sin q*cos q + 2*X.z t q*X.zq t q)

namespace Seed
variable (h : Seed X)
include h

theorem nonzero : ∀ t<0, ∀ q, X.D t q≠0 := fun _ b q => (h.D_pos b.le q).ne'
theorem mne : ∀ t<0, ∀ q, X.m t q≠0 := fun _ b q => (h.m_pos b.le q).ne'

theorem metric : OnPast X.D :=
  ((OnPast.const 1).add ((OnPast.const 2).mul h.time.b.cont)).sqrt

theorem mass : OnPast X.m :=
  h.metric.mul ((OnPast.sine.pow 2).add (h.time.z.cont.pow 2))

theorem drift : OnPast (β X) := h.time.I.cont.div h.mass h.mne

theorem strainQ : OnPast (bq X) :=
  h.drift.sub (((OnPast.const 2).mul OnPast.cosine).mul h.time.r.cont)

theorem metric_t : DT X.D (metricT X) := by
  intro t b q
  have e : 1+2*X.b t q≠0 := by linarith [(h.valid.2 t b.le).2.2.1 q]
  apply ((((h.time.b.time t b q).const_mul 2).const_add 1).sqrt e).congr_deriv
  rw [metricT,Correction.Fields.D,mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)]

theorem metric_first : First X.D (metricT X) (metricQ X) :=
  ⟨h.metric_t,fun _ b => h.metric_q b.le,
    h.time.b.dt.div h.metric h.nonzero,h.strainQ.div h.metric h.nonzero⟩

theorem mass_t : DT X.m (massT X) := by
  intro t b q
  apply ((h.metric_t _ b q).mul (((h.time.z.time _ b q).pow 2).const_add (sin q^2))).congr_deriv
  norm_num [massT]

theorem mass_first : First X.m (massT X) (massQ X) := by
  have s := (OnPast.sine.pow 2).add (h.time.z.cont.pow 2)
  have r := (OnPast.const 2).mul h.time.z.cont
  exact ⟨h.mass_t,fun _ b => h.mass_q b.le,
    (h.metric_first.ct.mul s).add (h.metric.mul (r.mul h.time.z.dt)),
    (h.metric_first.cq.mul s).add (h.metric.mul
      ((((OnPast.const 2).mul OnPast.sine).mul OnPast.cosine).add (r.mul h.time.zq.cont)))⟩

theorem flux_q : DQ X.I (massT X) := by
  intro t b q
  have e := ((h.laws.mass _ b.le q).hasDerivAt (Iic_mem_nhds b)).unique (h.mass_t t b q)
  exact ((h.laws.current _ b.le) q).hasDerivAt.congr_deriv e

theorem flux_first : First X.I (timeD X.I) (massT X) :=
  ⟨h.time.I.time,h.flux_q,h.time.I.dt,h.mass_first.ct⟩

end Seed

end

/-! ## Conservation of the full material mass before higher regularity -/

section
open MaterialPhase MaterialPhase.Chart
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F G H L : ℝ → ℝ → E} {f g : ℝ → ℝ → ℝ} {U V : ℝ → ℝ → ℂ}
variable {X : Correction.Fields} {t q x a b : ℝ} {j : ℕ}

theorem periodic_primitive (p : Function.Periodic (f t) (2*π)) (c : Continuous (f t)) (q : ℝ) :
    primitive f t (q+2*π) - primitive f t q = primitive f t (2*π) := by
  unfold primitive
  rw [intervalIntegral.integral_interval_sub_left (c.intervalIntegrable _ _)
    (c.intervalIntegrable _ _)]
  simpa only [zero_add] using p.intervalIntegral_add_eq q 0

namespace Seed
variable (h : Seed X)
include h

theorem period_I (b : t<0) : Function.Periodic (X.I t) (2*π) :=
  h.flux_period b (h.periodic _ b.le)

theorem period_D (b : t<0) : Function.Periodic (X.D t) (2*π) := by
  intro q
  rw [Correction.Fields.D,Correction.Fields.D,h.periodic _ b.le q]

theorem period_m (b : t<0) : Function.Periodic (X.m t) (2*π) := by
  intro q
  rw [Correction.Fields.m,Correction.Fields.m,h.period_D b q,sin_add_two_pi,h.period_z b.le q]

theorem mass_primitive : DT (primitive X.m) (fun t q => X.I t q - X.I t 0) := by
  intro t b q
  apply (primitive_t h.mass h.mass_first.ct h.mass_t t b q).congr_deriv
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => h.flux_q t b y) ((h.mass_first.ct.slice b).intervalIntegrable _ _)

theorem conserved (b : t<0) : primitive X.m t (2*π) = periodMass X := by
  have d (v : ℝ) (a : v<0) : HasDerivAt (fun s => primitive X.m s (2*π)) 0 v := by
    apply (h.mass_primitive _ a _).congr_deriv
    exact sub_eq_zero.mpr (by simpa only [zero_add] using h.period_I a 0)
  exact isOpen_Iio.is_const_of_deriv_eq_zero isPreconnected_Iio
    (fun s (e : s<0) => (d s e).differentiableAt.differentiableWithinAt)
    (fun s (e : s<0) => (d s e).deriv) (show t∈Iio (0:ℝ) from b)
    (show (-1:ℝ) ∈ Iio 0 by norm_num)

theorem mass_period (b : t<0) (q : ℝ) :
    (∫ y in q..q+2*π, X.m t y) = periodMass X := by
  rw [(h.period_m b).intervalIntegral_add_eq q 0,zero_add]
  exact h.conserved b

theorem positive_period : 0<periodMass X :=
  intervalIntegral.integral_pos (by positivity) (h.m_cont (by norm_num)).continuousOn
    (fun _ _ => (h.m_pos (by norm_num) _).le)
    ⟨0,⟨le_rfl,by positivity⟩,h.m_pos (by norm_num) _⟩

end Seed

end

end ChartRegularity

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.ChartRegularity.OnPast.compose
#print axioms MigrationGeometry.Carrier.ChartRegularity.PastTime.dt
#print axioms MigrationGeometry.Carrier.ChartRegularity.First.smooth
#print axioms MigrationGeometry.Carrier.ChartRegularity.First.transport
#print axioms MigrationGeometry.Carrier.ChartRegularity.PastTime.second
#print axioms MigrationGeometry.Carrier.ChartRegularity.OnPast.primitive
#print axioms MigrationGeometry.Carrier.ChartRegularity.primitive_t
#print axioms MigrationGeometry.Carrier.ChartRegularity.primitive_first
#print axioms MigrationGeometry.Carrier.ChartRegularity.exchange
#print axioms MigrationGeometry.Carrier.ChartRegularity.OnPast.pin
#print axioms MigrationGeometry.Carrier.ChartRegularity.OnPast.div
#print axioms MigrationGeometry.Carrier.ChartRegularity.OnPast.cast
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.metric_first
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.mass_first
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.flux_first
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.mass_primitive
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.conserved
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.mass_period
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.positive_period
