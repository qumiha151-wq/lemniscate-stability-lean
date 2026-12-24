import Migration.Carrier.ChartRegularity.FiniteConservation

/-! # The reciprocal metric coordinate, its inverse and both transport derivatives -/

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

/-- Normalize the integral of 1/D so that the angle retains period 2π.
The original vector D times the derivative in q becomes a multiple of
the derivative in the new angle, constant in space. -/
def invD (X : Correction.Fields) (t q : ℝ) := (X.D t q)⁻¹
def invDT (X : Correction.Fields) (t q : ℝ) := -metricT X t q / X.D t q ^ 2
def span (X : Correction.Fields) (t : ℝ) := primitive (invD X) t (2*π)
def factor (X : Correction.Fields) (t : ℝ) := 2*π / span X t
def factorT (X : Correction.Fields) (t : ℝ) :=
  2*π * (-primitive (invDT X) t (2*π) / span X t ^ 2)
def grid (X : Correction.Fields) (t q : ℝ) := factor X t * primitive (invD X) t q
def gridT (X : Correction.Fields) (t q : ℝ) :=
  factorT X t * primitive (invD X) t q + factor X t * primitive (invDT X) t q
def gridQ (X : Correction.Fields) (t q : ℝ) := factor X t * invD X t q
def backQ (X : Correction.Fields) (t : ℝ) := Function.invFun (grid X t)
def pull (X : Correction.Fields) (F : ℝ → ℝ → E) (t x : ℝ) := F t (backQ X t x)

namespace Seed
variable (h : Seed X)
include h

theorem invD_pos (b : t<0) (q : ℝ) : 0 < invD X t q := inv_pos.mpr (h.D_pos b.le q)

theorem cinv : OnPast (invD X) := h.metric.inv h.nonzero
theorem cinvT : OnPast (invDT X) :=
  h.metric_first.ct.neg.div (h.metric.pow 2) fun _ b q => pow_ne_zero _ (h.nonzero _ b q)

theorem prim_inv : First (primitive (invD X)) (primitive (invDT X)) (invD X) :=
  primitive_first h.cinv h.cinvT fun _ b q => (h.metric_t _ b q).inv (h.nonzero _ b q)

theorem span_pos (b : t<0) : 0<span X t :=
  intervalIntegral.integral_pos (by positivity) (h.cinv.slice b).continuousOn
    (fun q _ => (h.invD_pos b q).le) ⟨0,⟨le_rfl,by positivity⟩,h.invD_pos b 0⟩

theorem factor_pos (b : t<0) : 0<factor X t := div_pos (by positivity) (h.span_pos b)

theorem factor_t (b : t<0) : HasDerivAt (factor X) (factorT X t) t := by
  have d : HasDerivAt (span X) (primitive (invDT X) t (2*π)) t := h.prim_inv.time _ b _
  rw [show factor X = fun s => 2*π*(span X s)⁻¹ by funext s; rw [factor,div_eq_mul_inv]]
  exact (d.inv (h.span_pos b).ne').const_mul (2*π)

theorem cFactor : OnPast (fun t _ => factor X t) :=
  (OnPast.const (2*π)).div (h.prim_inv.cont.pin (2*π)) fun _ b _ => (h.span_pos b).ne'

theorem cFactorT : OnPast (fun t _ => factorT X t) :=
  (OnPast.const (2*π)).mul ((h.cinvT.primitive.pin (2*π)).neg.div
    ((h.prim_inv.cont.pin (2*π)).pow 2) fun _ b _ => pow_ne_zero _ (h.span_pos b).ne')

theorem grid_first : First (grid X) (gridT X) (gridQ X) :=
  ⟨fun _ b q => (h.factor_t b).mul (h.prim_inv.time _ b q),
   fun _ b q => (h.prim_inv.space _ b q).const_mul _,
   (h.cFactorT.mul h.prim_inv.cont).add (h.cFactor.mul h.prim_inv.ct),
   h.cFactor.mul h.cinv⟩

theorem grid_pos (b : t<0) (q : ℝ) : 0<gridQ X t q :=
  mul_pos (h.factor_pos b) (h.invD_pos b q)

end Seed

end

/-! ## Periodicity in both directions and the time derivative of a lift -/

section
open MaterialPhase MaterialPhase.Chart
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F G H L : ℝ → ℝ → E} {f g : ℝ → ℝ → ℝ} {U V : ℝ → ℝ → ℂ}
variable {X : Correction.Fields} {t q x a b : ℝ} {j : ℕ}
variable {s y v r z : ℝ} {d : ℝ → ℝ}

namespace Seed
variable (h : Seed X)
include h

theorem grid_add (b : t<0) (q : ℝ) : grid X t (q+2*π)=grid X t q+2*π := by
  have p : Function.Periodic (invD X t) (2*π) := fun y => congrArg Inv.inv (h.period_D b y)
  have y := sub_eq_iff_eq_add.mp (periodic_primitive p (h.cinv.slice b) q)
  have v : span X t ≠ 0 := (h.span_pos b).ne'
  rw [grid,grid,y,mul_add]
  change factor X t * span X t + _=_
  rw [factor,div_mul_cancel₀ _ v,add_comm]

theorem gridT_periodic (b : t<0) : Function.Periodic (gridT X t) (2*π) := by
  intro q
  apply (h.grid_first.time _ b _).unique
  exact ((h.grid_first.time _ b q).add_const (2*π)).congr_of_eventuallyEq
    ((eventually_lt_nhds b).mono fun _ u => h.grid_add u q)

theorem grid_mono (b : t<0) : StrictMono (grid X t) := by
  apply strictMono_of_deriv_pos
  intro q
  rw [(h.grid_first.space _ b q).deriv]
  exact h.grid_pos b q

theorem onto (b : t<0) : Function.Surjective (grid X t) :=
  full_lift (h.grid_first.cont.slice b) (h.grid_add b)

theorem right (b : t<0) (x : ℝ) : grid X t (backQ X t x) = x :=
  Function.rightInverse_invFun (h.onto b) x

theorem left (b : t<0) (q : ℝ) : backQ X t (grid X t q) = q :=
  Function.leftInverse_invFun (h.grid_mono b).injective q

theorem back_add (b : t<0) (x : ℝ) : backQ X t (x+2*π) = backQ X t x + 2*π := by
  apply (h.grid_mono b).injective
  rw [h.right b,h.grid_add b,h.right b]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem pull_periodic (b : t<0) (p : Function.Periodic (F t) (2*π)) :
    Function.Periodic (pull X F t) (2*π) := by
  intro x
  rw [pull,pull,h.back_add b,p]

end Seed

end

/-! ## A joint inverse at finite order and both transport formulas -/

section
open MaterialPhase MaterialPhase.Chart
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F G H L : ℝ → ℝ → E} {f g : ℝ → ℝ → ℝ} {U V : ℝ → ℝ → ℂ}
variable {X : Correction.Fields} {t q x a b : ℝ} {j : ℕ}
variable {s y v r z : ℝ} {d : ℝ → ℝ}

theorem inverse_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : E → E} {x : E} {D : E ≃L[ℝ] E} {S : Set E}
    (c : ContDiffAt ℝ 1 f x) (d : HasFDerivAt f (D : E →L[ℝ] E) x)
    (s : S ∈ 𝓝 x) (r : LeftInvOn g f S) :
    f '' S ∈ 𝓝 (f x) ∧ ContDiffAt ℝ 1 g (f x) ∧
    HasFDerivAt g (D.symm : E →L[ℝ] E) (f x) := by
  have n : (1 : WithTop ℕ∞) ≠ 0 := by simp
  let k := c.localInverse d n
  have v : ContDiffAt ℝ 1 k (f x) := c.to_localInverse d n
  have e : ∀ᶠ y in 𝓝 (f x), k y ∈ S ∧ f (k y) = y := by
    refine Eventually.and (v.continuousAt.preimage_mem_nhds ?_)
      (c.hasStrictFDerivAt' d n).eventually_right_inverse
    rwa [show k (f x) = x from c.localInverse_apply_image d n]
  have w : g =ᶠ[𝓝 (f x)] k := e.mono fun y ⟨i,j⟩ => (congrArg g j.symm).trans (r i)
  exact ⟨e.mono fun y ⟨i,j⟩ => ⟨k y,i,j⟩,v.congr_of_eventuallyEq w,
    (c.hasStrictFDerivAt' d n).to_localInverse.hasFDerivAt.congr_of_eventuallyEq w⟩

namespace Seed
variable (h : Seed X)
include h

theorem lift_back (b : t<0) (x : ℝ) :
    ContDiffAt ℝ 1 (lift (backQ X)) (t,x) ∧
    HasFDerivAt (lift (backQ X))
      ((triangular (gridT X t (backQ X t x)) (gridQ X t (backQ X t x))
        (h.grid_pos b _).ne').symm : ℝ × ℝ →L[ℝ] ℝ × ℝ) (t,x) := by
  let y := backQ X t x
  let F := lift (grid X)
  let L := triangular (gridT X t y) (gridQ X t y) (h.grid_pos b _).ne'
  have c : ContDiffAt ℝ 1 F (t,y) := contDiffAt_fst.prodMk (h.grid_first.smooth b y)
  have l := c.differentiableAt (by simp)
  have d : HasFDerivAt F (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (t,y) := by
    apply l.hasFDerivAt.congr_fderiv
    apply ContinuousLinearMap.ext
    intro v
    rw [MaterialPhase.total l ((hasDerivAt_id' t).prodMk (h.grid_first.time _ b y))
      ((hasDerivAt_const y t).prodMk (h.grid_first.space _ b y))]
    change _ = (v.1,gridT X t y * v.1 + gridQ X t y * v.2)
    simp [Prod.smul_mk,mul_comm]
  have i : LeftInvOn (lift (backQ X)) F past :=
    fun z v => Prod.ext rfl (h.left v.1 z.2)
  have v := (inverse_one c d (open_past.mem_nhds (show (t,y)∈past from ⟨b,mem_univ _⟩)) i).2
  rwa [show F (t,y) = (t,x) from Prod.ext rfl (h.right b x)] at v

theorem back_cont : OnPast (backQ X) := fun _ b x => (h.lift_back b x).1.snd.continuousAt

theorem back_x (b : t<0) (x : ℝ) :
    HasDerivAt (backQ X t) (gridQ X t (backQ X t x))⁻¹ x := by
  apply ((h.lift_back b x).2.snd.comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))).congr_deriv
  change ((1:ℝ)-_*0)/_=_
  simp

theorem back_t (b : t<0) (x : ℝ) :
    HasDerivAt (fun v => backQ X v x) (-gridT X t (backQ X t x) / gridQ X t (backQ X t x)) t := by
  apply ((h.lift_back b x).2.snd.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))).congr_deriv
  change ((0:ℝ)-_*1)/_=_
  rw [zero_sub,mul_one]

end Seed

end

/-! ## Differentiation in normalized angle and transport to a fixed circle -/

section
open MaterialPhase MaterialPhase.Chart
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F G H L : ℝ → ℝ → E} {f g : ℝ → ℝ → ℝ} {U V : ℝ → ℝ → ℂ}
variable {X : Correction.Fields} {t q x a b : ℝ} {j : ℕ}
variable {s y v r z : ℝ} {d : ℝ → ℝ}

/-- Angular differentiation in x, written at the old parameter q. -/
def DX (X : Correction.Fields) (F G : ℝ → ℝ → E) :=
  DQ F (fun t q => gridQ X t q • G t q)

namespace Seed
variable (h : Seed X)
include h

omit [NormedSpace ℝ E] in
theorem pull_cont (c : OnPast F) : OnPast (pull X F) := c.compose h.back_cont

theorem dx_pull (d : DX X F G) : DQ (pull X F) (pull X G) := by
  intro t b x
  apply ((d _ b (backQ X t x)).scomp x (h.back_x b x)).congr_deriv
  exact inv_smul_smul₀ (h.grid_pos b _).ne' _

theorem dt_pull (u : DT F G) (d : DX X F H) (a : OnPast G) (c : OnPast H) :
    DT (pull X F) (pull X (fun t q => G t q-gridT X t q • H t q)) := by
  have y : First F G (fun t q => gridQ X t q • H t q) :=
    ⟨u,d,a,fun _ b q => (h.grid_first.cq _ b q).smul (c _ b q)⟩
  intro t b x
  apply (y.transport b (h.back_t b x)).congr_deriv
  rw [smul_smul,div_mul_cancel₀ _ (h.grid_pos b _).ne',neg_smul,←sub_eq_add_neg]
  rfl

theorem grid_mixed : DQ (gridT X) (fun t q =>
    factorT X t * invD X t q + factor X t * invDT X t q) := by
  intro t b q
  exact ((primitive_q h.cinv _ b q).const_mul (factorT X t)).add
    ((primitive_q h.cinvT _ b q).const_mul (factor X t))

theorem gridQ_t : DT (gridQ X) (fun t q =>
    factorT X t * invD X t q + factor X t * invDT X t q) :=
  fun _ b q => (h.factor_t b).mul ((h.metric_t _ b q).inv (h.nonzero _ b q))

theorem gridQ_q : DQ (gridQ X) (fun t q =>
    factor X t * (-metricQ X t q / X.D t q ^ 2)) :=
  fun _ b q => ((h.metric_q b.le q).inv (h.nonzero _ b q)).const_mul _

theorem gridQ_period (b : t<0) : Function.Periodic (gridQ X t) (2*π) := by
  intro q
  rw [gridQ,gridQ,invD,invD,h.period_D b q]

theorem gridQ_first : First (gridQ X)
    (fun t q => factorT X t * invD X t q + factor X t * invDT X t q)
    (fun t q => factor X t * (-metricQ X t q / X.D t q ^ 2)) :=
  ⟨h.gridQ_t,h.gridQ_q,(h.cFactorT.mul h.cinv).add (h.cFactor.mul h.cinvT),
    h.cFactor.mul (h.metric_first.cq.neg.div (h.metric.pow 2)
      fun _ b q => pow_ne_zero _ (h.nonzero _ b q))⟩

end Seed

end

end ChartRegularity

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.prim_inv
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.grid_first
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.grid_pos
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.gridT_periodic
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.left
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.right
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.pull_periodic
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.lift_back
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.back_x
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.back_t
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.dx_pull
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.dt_pull
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.grid_mixed
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.gridQ_first
