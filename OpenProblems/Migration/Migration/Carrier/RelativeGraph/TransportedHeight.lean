import Migration.Carrier.RelativeGraph.ClosedHeight
import Migration.Stress.Displacement

/-! # Relative height energy along a geometric motion -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace RelativeGraph

section
open Stress
variable {M : Stress.Motion} {S t x y q m b L : ℝ} {X : ℝ → SectionData} {v : ℝ → ℝ}

def energy (M : Stress.Motion) (X : ℝ → SectionData) (t : ℝ) :=
  ∫ s in (0:ℝ)..M.L t, (X t).measureE s/2

def materialE (M : Stress.Motion) (X : ℝ → SectionData) (t s : ℝ) :=
  (M.v t s * (X t).i s - M.F t s * (X t).N s)*((X t).r s^2+(X t).f s^2)/2 +
    (X t).W s*((X t).r s*((X t).U s + M.v t s*(X t).f s) +
      (X t).f s*((X t).Us s + M.v t s*(X t).g s - M.K t s*M.F t s*(X t).f s))

/-- The three material derivatives are taken at fixed normalized arclength q.
No energy or dissipation inequality is part of these hypotheses. -/
structure Moving (M : Stress.Motion) (S : ℝ) (X : ℝ → SectionData) : Prop where
  flow : Stress.Flow M S
  curvature : ∀ t, (X t).k=M.K t
  force : ∀ t, (X t).F=M.F t
  space : ∀ t∈Ioo 0 S, (X t).Regular
  period : ∀ t∈Ioo 0 S, (X t).measureE (M.L t) = (X t).measureE 0
  cr : Joint (fun t => (X t).r)
  cf : Joint (fun t => (X t).f)
  cg : Joint (fun t => (X t).g)
  cU : Joint (fun t => (X t).U)
  cUs : Joint (fun t => (X t).Us)
  cw : Joint (fun t => (X t).W)
  ci : Joint (fun t => (X t).i)
  cn : Joint (fun t => (X t).N)
  dw : ∀ t∈Ioo 0 S, ∀ q, HasDerivAt (fun u => (X u).W (q*M.L u))
    (let s := q*M.L t
     M.v t s*(X t).i s - M.F t s*(X t).N s) t
  dr : ∀ t∈Ioo 0 S, ∀ q, HasDerivAt (fun u => (X u).r (q*M.L u))
    (let s := q*M.L t
     (X t).U s + M.v t s*(X t).f s) t
  df : ∀ t∈Ioo 0 S, ∀ q, HasDerivAt (fun u => (X u).f (q*M.L u))
    (let s := q*M.L t
     (X t).Us s + M.v t s*(X t).g s - M.K t s*M.F t s*(X t).f s) t

end

/-! ## Continuity and material derivative of the density -/

section
open Stress
variable {M : Stress.Motion} {S t x y q m b L : ℝ} {X : ℝ → SectionData} {v : ℝ → ℝ}
namespace Moving
variable (d : Moving M S X)
include d

theorem cont : Joint (fun t s => (X t).measureE s/2) :=
  (d.cw.mul ((d.cr.pow 2).add (d.cf.pow 2))).div_const 2

theorem continuous_energy : Continuous (energy M X) :=
  c_period d.flow.cL d.cont

theorem time_cont : Joint (materialE M X) := by
  have hv := d.flow.cv
  have hk := d.flow.ck
  have hF := d.flow.cF
  have hr := d.cr
  have hf := d.cf
  have hg := d.cg
  have hU := d.cU
  have hUs := d.cUs
  have hw := d.cw
  have hi := d.ci
  have hn := d.cn
  unfold Joint at *
  unfold materialE
  fun_prop

theorem time (t : ℝ) (ht : t ∈ Ioo 0 S) (q : ℝ) :
    HasDerivAt (fun u => mat M.L (fun t s => (X t).measureE s/2) u q)
      (mat M.L (materialE M X) t q) t := by
  have e := ((d.dw t ht q).mul (((d.dr t ht q).pow 2).add ((d.df t ht q).pow 2))).div_const 2
  apply e.congr_deriv
  simp only [Pi.add_apply,Pi.pow_apply,mat,materialE]
  ring

end Moving

end

/-! ## Cancellation of tangential transport on the changing period -/

section
open Stress
variable {M : Stress.Motion} {S t x y q m b L : ℝ} {X : ℝ → SectionData} {v : ℝ → ℝ}
namespace Moving
variable (d : Moving M S X)
include d

/-- A change of tangential speed only changes a periodic flux. -/
theorem law (ht : t ∈ Ioo 0 S) (s : ℝ) :
    M.Lt t*((X t).measureE s/2) + M.L t*materialE M X t s =
      M.L t*((X t).evolution s +
        (M.vs t s*(X t).measureE s + M.v t s*(X t).measureEs s)/2) := by
  have h := motion_identity (a:=(X t).a s) (i:=(X t).i s) (j:=(X t).N s)
    (r:=(X t).r s) (f:=(X t).f s) (g:=(X t).g s) (U:=(X t).U s) (V:=(X t).Us s)
    (w:=M.v t s) (v:=M.vs t s) (k:=M.K t s) (F:=M.F t s) rfl
  rw [←(d.flow.first_law ht s).1,SectionData.evolution,d.curvature,d.force,
    SectionData.measureE,SectionData.measureEs,variation,materialE,SectionData.W]
  unfold density at h ⊢
  linear_combination (M.L t) * h

theorem derivative (ht : t ∈ Ioo 0 S) :
    HasDerivAt (energy M X) (∫ s in (0:ℝ)..M.L t, (X t).evolution s) t := by
  have k := Ioo_subset_Icc_self ht
  have h := d.space t ht
  have cv : Continuous (M.v t) := d.flow.cv.comp (continuous_const.prodMk continuous_id)
  have c := (((d.flow.cv_s ht).mul h.continuousE).add (cv.mul h.slopeE)).div_const 2
  refine period_deriv (R:=fun s => M.v t s*(X t).measureE s/2) ht d.flow.cL d.flow.cLt
    d.cont d.time_cont d.flow.dl d.time h.variation c ?_ ?_ (d.law ht)
  · exact fun s => ((d.flow.dv t k s).mul (h.derivative s)).div_const 2
  · have w := d.flow.pv t k 0
    rw [zero_add] at w
    rw [d.period t ht,w]

end Moving

end

/-! ## The moving energy inequality including intervals of short length -/

section
open Stress
variable {M : Stress.Motion} {S t x y q m b L : ℝ} {X : ℝ → SectionData} {v : ℝ → ℝ}
namespace Moving
variable (d : Moving M S X)
include d

theorem nonneg (ht : t ∈ Icc 0 S) : 0 ≤ energy M X t := by
  apply intervalIntegral.integral_nonneg (d.flow.pos t ht).le
  intro x _
  unfold SectionData.measureE density
  positivity

/-- It suffices to bound the length from below at times when the spatial
weight or its normal derivative is nonzero somewhere on the curve. -/
theorem balance (ht : t ∈ Ioo 0 S)
    (h : M.L t < 1 → ∀ x∈Icc 0 (M.L t), (X t).a x=0 ∧ (X t).N x=0)
    (p : 0≤b) (a : Continuous v) (w : ∀ x∈Icc 0 (M.L t), 0≤v x)
    (z : (∫ x in (0:ℝ)..M.L t, v x) ≤ L)
    (e : (X t).spatialFlux m (M.L t) = (X t).spatialFlux m 0)
    (k : ∀ x∈Icc 0 (M.L t), (X t).Controlled m b v x) :
    deriv (energy M X) t ≤ 2*cost m L*energy M X t +
      ∫ x in (0:ℝ)..M.L t, (X t).remainder m L b x := by
  rw [(d.derivative ht).deriv]
  rcases lt_or_ge (M.L t) 1 with u|u
  · have i := Ioo_subset_Icc_self ht
    have l := (d.flow.pos t i).le
    have r : (∫ x in (0:ℝ)..M.L t, (X t).evolution x) = ∫ _x in (0:ℝ)..M.L t, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le l]
      intro x hx
      obtain ⟨j,n⟩ := h u x hx
      simp [SectionData.evolution,action,variation,j,n]
    rw [r,intervalIntegral.integral_zero]
    have j := (intervalIntegral.integral_nonneg l w).trans z
    have c : 0 ≤ cost m L := by unfold cost; positivity
    refine add_nonneg (mul_nonneg (by positivity) (d.nonneg i)) (intervalIntegral.integral_nonneg l ?_)
    intro x _
    unfold SectionData.remainder edge
    positivity
  have r := (d.space t ht).integrated u p a w z e k
  unfold energy
  rw [intervalIntegral.integral_div]
  linarith only [r]

end Moving

end

/-! ## A time integral suffices for the growth coefficient -/

section
open Stress
variable {M : Stress.Motion} {S t x y q m b L : ℝ} {X : ℝ → SectionData} {v : ℝ → ℝ}
namespace Moving
variable (d : Moving M S X)
include d

/-- The coefficient may have arbitrarily high spikes. The margin y
absorbs the edge error, with no lower bound on the initial energy. -/
theorem propagation (p : 0≤y) (a : Continuous v) (w : ∀ t∈Icc 0 S, 0≤v t)
    (z : 2*(∫ t in (0:ℝ)..S, v t) ≤ 1)
    (k : ∀ t∈Ioo 0 S, deriv (energy M X) t ≤ v t * (energy M X t + y)) :
    energy M X S ≤ 2*energy M X 0 + y := by
  have l := d.flow.dur.le
  obtain ⟨r,hr,h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr l) d.continuous_energy.continuousOn
  have f : 0 ≤ energy M X r + y := add_nonneg (d.nonneg hr) p
  have s : 0 ≤ᵐ[volume.restrict (Ioc 0 S)] v :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => w t (Ioc_subset_Icc_self ht)
  have u := intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2 s
    (a.intervalIntegrable _ _)
  have g : Ioo 0 r ⊆ Ioo 0 S := Ioo_subset_Ioo le_rfl hr.2
  have e := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (g':=deriv (energy M X)) (g:=energy M X) (φ:=fun t => v t * (energy M X r + y)) hr.1
    d.continuous_energy.continuousOn
    (fun t ht => (d.derivative (g ht)).differentiableAt.hasDerivAt.hasDerivWithinAt)
    ((a.mul_const _).integrableOn_Icc (μ:=volume)) (by
      intro t ht
      have i := Ioo_subset_Icc_self (g ht)
      exact (k t (g ht)).trans (mul_le_mul_of_nonneg_left
        (add_le_add_left (h i) _) (w t i)))
  rw [intervalIntegral.integral_mul_const] at e
  have j : 2*(∫ t in (0:ℝ)..r, v t) ≤ 1 := by linarith only [u,z]
  apply (show energy M X S ≤ energy M X r from h ⟨l,le_rfl⟩).trans
  linear_combination 2*e + mul_le_mul_of_nonneg_right j f

end Moving

end

/-! ## Observing the final time without differentiating the motion there -/

section
open Stress
variable {M : Stress.Motion} {S t x y q m b L : ℝ} {X : ℝ → SectionData} {v : ℝ → ℝ}
namespace Moving
variable (d : Moving M S X)
include d

/-- Pointwise control is valid at the terminal time. We need only two
spatial derivatives (of W and r) there and no final time derivative. -/
theorem center (h : 1≤M.L S) (p : x∈Icc 0 (M.L S)) (a : (X S).a x=1)
    (dw : ∀ y, HasDerivAt (X S).W ((X S).i y) y)
    (dr : ∀ y, HasDerivAt (X S).r ((X S).f y) y) (ce : Continuous (X S).e)
    (k : ∀ y∈Icc 0 (M.L S), |(X S).i y| ≤ (X S).a y*((X S).a y+(X S).e y)) :
    (X S).r x^2 ≤ 8*energy M X S +
      ∫ y in (0:ℝ)..M.L S, (X S).e y^2*(X S).r y^2 := by
  have ci : Continuous (X S).i := d.ci.comp (continuous_const.prodMk continuous_id)
  have cf : Continuous (X S).f := d.cf.comp (continuous_const.prodMk continuous_id)
  have o := observed (W:=(X S).W) (E:=fun y => (X S).e y^2) h p
    (by simp [SectionData.W,a]) dw dr ci cf (ce.pow 2) (fun y _ => sq_nonneg _) (by
      intro y z
      unfold SectionData.W
      exact (k y z).trans (by
        nlinarith [sq_nonneg ((X S).a y - (X S).e y),sq_nonneg ((X S).a y),sq_nonneg ((X S).e y)]))
  unfold energy
  rw [intervalIntegral.integral_div]
  change _ ≤ 4*(∫ y in (0:ℝ)..M.L S, (X S).measureE y) + _ at o
  linarith only [o]

end Moving

end

end RelativeGraph

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.RelativeGraph.Moving.time
#print axioms MigrationGeometry.Carrier.RelativeGraph.Moving.continuous_energy
#print axioms MigrationGeometry.Carrier.RelativeGraph.Moving.derivative
#print axioms MigrationGeometry.Carrier.RelativeGraph.Moving.nonneg
#print axioms MigrationGeometry.Carrier.RelativeGraph.Moving.balance
#print axioms MigrationGeometry.Carrier.RelativeGraph.Moving.propagation
#print axioms MigrationGeometry.Carrier.RelativeGraph.Moving.center
