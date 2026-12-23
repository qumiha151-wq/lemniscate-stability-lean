import Migration.Carrier.Correction.ChartPositivity

/-! # Recover the strain and density derivatives and exact flux trace from a continuous quotient -/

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

theorem extend_derivative (v : ∀ᶠ y in 𝓝[≠] x, HasDerivAt f (g y) y)
    (c : ContinuousAt f x) (d : ContinuousAt g x) : HasDerivAt f (g x) x := by
  have e : DifferentiableOn ℝ f {y | HasDerivAt f (g y) y} :=
    fun y h => (show HasDerivAt f (g y) y from h).differentiableAt.differentiableWithinAt
  have z : Tendsto (deriv f) (𝓝[≠] x) (𝓝 (g x)) :=
    (d.tendsto.mono_left nhdsWithin_le_nhds).congr' (v.mono fun _ h => h.deriv.symm)
  have l := hasDerivWithinAt_Iic_of_tendsto_deriv e c.continuousWithinAt
    (nhdsLT_le_nhdsNE x v) (z.mono_left (nhdsLT_le_nhdsNE x))
  have r := hasDerivWithinAt_Ici_of_tendsto_deriv e c.continuousWithinAt
    (nhdsGT_le_nhdsNE x v) (z.mono_left (nhdsGT_le_nhdsNE x))
  simpa only [Iic_union_Ici,hasDerivWithinAt_univ] using l.union r

theorem punctured (q : ℝ) : ∀ᶠ y in 𝓝[≠] q, sin y≠0 := by
  by_cases s : sin q=0
  · have z : cos q≠0 := by intro h; simpa [h,s] using sin_sq_add_cos_sq q
    have g := (hasDerivAt_sin q).tendsto_nhdsNE z
    rw [s] at g
    exact g.eventually (eventually_mem_nhdsWithin)
  exact ((continuous_sin.continuousAt.eventually_ne s).filter_mono nhdsWithin_le_nhds)

def β (X : Fields) (t q : ℝ) := X.I t q / X.m t q
def bq (X : Fields) (t q : ℝ) := β X t q - 2*cos q*X.r t q

theorem away (k : X.Laws) (u : t≤0) (s : sin q≠0) :
    HasDerivAt (X.b t) (bq X t q) q := by
  have h := ((k.middle t u q).div ((hasDerivAt_sin q).pow 2) (pow_ne_zero 2 s)).add_const (X.a t)
  apply HasDerivAt.congr_of_eventuallyEq (h.congr_deriv _) _
  swap
  · filter_upwards [continuous_sin.continuousAt.eventually_ne s] with y v
    change X.b t y = X.f t y / sin y^2 + X.a t
    rw [Fields.f]
    rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 v),sub_add_cancel]
  · simp only [Fields.f,k.ratio t u q,bq,β,Pi.pow_apply]
    push_cast
    simp only [div_eq_mul_inv]
    field_simp

end

/-! ## Continuous quotients suffice to identify the exact derivative and flux trace at a turn -/

section
open Correction SlowHeat
variable {X : Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}

namespace Chart

/-- Spatial regularity assumed for the divided field is only continuity. -/
structure Sound (X : Fields) : Prop where
  valid : X.Admissible
  divided : ∀ t≤0, Continuous (X.r t)

namespace Sound
variable (h : Sound X)
include h

theorem laws : X.Laws := h.valid.1

theorem m_pos (u : t≤0) (q : ℝ) : 0<X.m t q := (h.valid.2 t u).2.1 q

theorem D_pos (u : t≤0) (q : ℝ) : 0<X.D t q :=
  sqrt_pos.mpr (by linarith [(h.valid.2 t u).2.2.1 q])

theorem b_cont (u : t≤0) : Continuous (X.b t) := by
  have e : X.b t = fun q => sin q*X.r t q+X.a t :=
    funext fun q => sub_eq_iff_eq_add.mp (h.laws.ratio t u q)
  rw [e]
  exact (continuous_sin.mul (h.divided t u)).add continuous_const

theorem m_cont (u : t≤0) : Continuous (X.m t) := by
  have z : Continuous (X.z t) :=
    continuous_iff_continuousAt.mpr fun q => (h.laws.bend t u q).continuousAt
  exact ((continuous_const.add (continuous_const.mul (h.b_cont u))).sqrt).mul
    ((continuous_sin.pow 2).add (z.pow 2))

theorem bq_cont (u : t≤0) : Continuous (bq X t) :=
  (((h.laws.current t u).continuous).div (h.m_cont u) (fun q => (h.m_pos u q).ne')).sub
    ((continuous_const.mul continuous_cos).mul (h.divided t u))

theorem strain (u : t≤0) (q : ℝ) : HasDerivAt (X.b t) (bq X t q) q :=
  extend_derivative ((punctured q).mono fun _ s => away h.laws u s)
    (h.b_cont u).continuousAt (h.bq_cont u).continuousAt

theorem turn (u : t≤0) (s : sin q=0) : β X t q = 3*cos q*X.r t q := by
  have a := (hasDerivAt_sin q).tendsto_slope_zero
  have c := (h.divided t u).continuousAt (x:=q)
  have y : Tendsto (fun x => q+x) (𝓝 0) (𝓝 q) := by
    simpa using (tendsto_const_nhds (x:=q)).add (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0))
  have d := a.mul ((c.tendsto.comp y).mono_left nhdsWithin_le_nhds)
  have e : HasDerivAt (fun y => sin y*X.r t y) (cos q*X.r t q) q := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simpa only [Function.comp_def,s,zero_mul,sub_zero,smul_mul_assoc] using d
  have v : (fun y => sin y*X.r t y) = fun y => X.b t y - X.a t :=
    funext fun y => (h.laws.ratio t u y).symm
  rw [v] at e
  have i := e.unique ((h.strain u q).sub_const (X.a t))
  unfold bq at i
  linarith

end Sound
end Chart

end

/-! ## Spatial regularity of the mass and the exact turning value of the current -/

section
open Correction SlowHeat
variable {X : Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}

namespace Chart
namespace Sound
variable (h : Sound X)
include h

theorem metric_sq (u : t≤0) (q : ℝ) : X.D t q^2 = 1+2*X.b t q :=
  Real.sq_sqrt (by linarith [(h.valid.2 t u).2.2.1 q])

theorem metric_q (u : t≤0) (q : ℝ) :
    HasDerivAt (X.D t) (bq X t q / X.D t q) q := by
  have p : 0<1+2*X.b t q := by linarith [(h.valid.2 t u).2.2.1 q]
  apply ((((h.strain u q).const_mul 2).const_add 1).sqrt p.ne').congr_deriv
  change 2*bq X t q/(2*X.D t q)=_
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)]

theorem mass_q (u : t≤0) (q : ℝ) :
    HasDerivAt (X.m t)
      (bq X t q / X.D t q * (sin q^2 + X.z t q^2) +
        X.D t q * (2*sin q*cos q + 2*X.z t q*X.zq t q)) q := by
  apply ((h.metric_q u q).mul
    (((hasDerivAt_sin q).pow 2).add ((h.laws.bend t u q).pow 2))).congr_deriv
  norm_num

theorem flux_turn (u : t≤0) (s : sin q=0) :
    X.I t q = 3*cos q*X.r t q*X.m t q ∧ bq X t q = cos q*X.r t q := by
  have k := h.turn u s
  exact ⟨(div_eq_iff (h.m_pos u q).ne').mp k,by unfold bq; linarith⟩

end Sound
end Chart

end

/-! ## The original pulse quotient and the correction quotient are continuous together -/

section
open Correction SlowHeat
variable {X : Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}

namespace Chart
variable {A : Setup} {v : Path}

theorem pulse_ratio (A : Setup) (u : t≤0) :
    Continuous (fun q => (A.input t q).b / sin q) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  by_cases s : sin q=0
  · apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [A.F.A.absent (Input.off_turn A.F s)] with y w
    change A.F.B A.l A.N t y / sin y = 0
    rw [A.F.absent_B w,zero_div]
  exact (A.F.B_smooth A.gain A.large u).continuous.continuousAt.div continuous_sin.continuousAt s

theorem from_solution (h : Solves A v) (a : Safe A v)
    (r : ∀ t≤0, Continuous (fun q => (v t q).r)) : Sound (total A v) :=
  ⟨a.admissible h,fun t u => (pulse_ratio A u).add
    ((continuous_const (y:=scale t)).mul (r t u))⟩

end Chart

end

end MaterialPhase

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MaterialPhase.extend_derivative
#print axioms MigrationGeometry.Carrier.MaterialPhase.away
#print axioms MigrationGeometry.Carrier.MaterialPhase.Chart.Sound.strain
#print axioms MigrationGeometry.Carrier.MaterialPhase.Chart.Sound.turn
#print axioms MigrationGeometry.Carrier.MaterialPhase.Chart.Sound.mass_q
#print axioms MigrationGeometry.Carrier.MaterialPhase.Chart.Sound.flux_turn
#print axioms MigrationGeometry.Carrier.MaterialPhase.Chart.from_solution
