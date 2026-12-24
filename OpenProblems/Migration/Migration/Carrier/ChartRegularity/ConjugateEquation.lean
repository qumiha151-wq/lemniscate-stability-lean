import Migration.Carrier.ChartRegularity.StressQuotient

/-! # Normalize the principal part to two heat equations with opposite signs -/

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

/-- The real coefficient that occurs once in the vector equation and
twice in the evolution of the squared norm. -/
def stretchRate (X : Correction.Fields) (t q : ℝ) :=
  betaQ X t q + (metricT X t q-β X t q*metricQ X t q)/X.D t q

def velocityX (X : Correction.Fields) (t q : ℝ) :=
  stretchRate X t q - factorT X t/factor X t

namespace Seed
variable (h : Seed X)
include h

theorem stretch_cont : OnPast (stretchRate X) :=
  h.beta_first.cq.add
    ((h.metric_first.ct.sub (h.drift.mul h.metric_first.cq)).div h.metric h.nonzero)

theorem velocityX_cont : OnPast (velocityX X) :=
  h.stretch_cont.sub (h.cFactorT.div h.cFactor fun _ b _ => (h.factor_pos b).ne')

theorem speed_dx : DX X (speed X) (velocityX X) := by
  intro t b q
  apply (((h.beta_first.space t b q).mul (h.gridQ_q t b q)).sub
    (h.grid_mixed t b q)).congr_deriv
  have d := h.nonzero t b q
  have c := (h.factor_pos b).ne'
  dsimp only [gridQ,invD,invDT,velocityX,stretchRate,smul_eq_mul]
  field_simp
  ring

theorem scale_rate (b : t<0) (q : ℝ) :
    stretchRate X t q * X.D t q =
      metricT X t q + betaQ X t q * X.D t q - β X t q * metricQ X t q := by
  rw [stretchRate,add_mul,div_mul_cancel₀ _ (h.nonzero _ b q)]
  ring

theorem balance_rate (b : t<0) (q : ℝ) :
    massT X t q - β X t q * massQ X t q = betaQ X t q * X.m t q := by
  have n := h.mne _ b q
  rw [β,betaQ]
  field_simp

theorem norm_rate (b : t<0) (q : ℝ) :
    metricT X t q * X.m t q + X.D t q * massT X t q -
      β X t q * (metricQ X t q * X.m t q + X.D t q * massQ X t q) =
    stretchRate X t q * (X.D t q * X.m t q) := by
  rw [←mul_assoc (stretchRate X t q),h.scale_rate b]
  linear_combination X.D t q * h.balance_rate b q

theorem grid_scale (b : t<0) (q : ℝ) : X.D t q * gridQ X t q = factor X t := by
  rw [gridQ,invD,mul_left_comm,mul_inv_cancel₀ (h.nonzero _ b q),mul_one]

end Seed

end

/-! ## Trace identity for the complex rate via mass conservation -/

section
open MaterialPhase MaterialPhase.Chart
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F G H L : ℝ → ℝ → E} {f g : ℝ → ℝ → ℝ} {U V : ℝ → ℝ → ℂ}
variable {X : Correction.Fields} {t q x a b : ℝ} {j : ℕ}
variable {s y v r z : ℝ} {d : ℝ → ℝ}

theorem stress_square (X : Correction.Fields) (t q : ℝ) :
    Chart.stress X t q * conj (Chart.stress X t q) = (↑(X.D t q*X.m t q):ℂ) := by
  rw [Complex.mul_conj,←Complex.sq_norm,m_eq,Chart.stress,norm_mul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  push_cast
  ring

theorem derivative_conj {w : ℝ → ℂ} {z : ℂ} (d : HasDerivAt w z t) :
    HasDerivAt (fun u => conj (w u)) (conj z) t :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t d

theorem norm_identity {A D B : ℂ} {R : ℝ} (v : A≠0)
    (j : D*A*conj A + A*conj (D*A) - B =
      (R:ℂ)*(A*conj A))
    {L : ℂ} (e : B = L*A*conj A + A*conj (L*A)) :
    D-L+conj (D-L)=(R:ℂ) := by
  rw [e,map_mul,map_mul] at j
  apply mul_right_cancel₀ (mul_ne_zero v ((map_ne_zero (starRingEnd ℂ)).mpr v))
  rw [map_sub]
  linear_combination j

namespace Seed
variable (h : Seed X)
include h

theorem stress_sq_t (b : t<0) (q : ℝ) :
    stressT X t q * conj (Chart.stress X t q) + Chart.stress X t q * conj (stressT X t q) =
    (↑(metricT X t q * X.m t q + X.D t q * massT X t q):ℂ) := by
  have e := h.stress_first.time _ b q
  apply (e.mul (derivative_conj e)).unique
  exact ((h.metric_t _ b q).mul (h.mass_t _ b q)).ofReal_comp.congr_of_eventuallyEq
    (Eventually.of_forall fun s => stress_square X s q)

theorem stress_sq_q (b : t<0) (q : ℝ) :
    stressQ X t q * conj (Chart.stress X t q) + Chart.stress X t q * conj (stressQ X t q) =
    (↑(metricQ X t q * X.m t q + X.D t q * massQ X t q):ℂ) := by
  have e := h.stress_first.space _ b q
  apply (e.mul (derivative_conj e)).unique
  exact ((h.metric_first.space _ b q).mul (h.mass_first.space _ b q)).ofReal_comp.congr_of_eventuallyEq
    (Eventually.of_forall fun s => stress_square X t s)

theorem trace_rate (b : t<0) (q : ℝ) :
    let Z := logRate X t q - (advection X t q:ℂ)*logSlope X t q
    Z+conj Z = (stretchRate X t q:ℂ) := by
  apply norm_identity (h.stress_ne t b q)
    (B:=(β X t q:ℂ)*(stressQ X t q*conj (Chart.stress X t q)+Chart.stress X t q*conj (stressQ X t q)))
  · rw [←h.stress_t_eq b,h.stress_sq_t b,h.stress_sq_q b,stress_square,
      ←Complex.ofReal_mul,←Complex.ofReal_sub,h.norm_rate b,Complex.ofReal_mul]
  rw [h.stress_q_eq b,advection,Complex.ofReal_mul]
  simp only [map_mul,Complex.conj_ofReal]
  ring

end Seed

end

/-! ## Differentiate the vector law and account for every moving-frame term -/

section
open MaterialPhase MaterialPhase.Chart
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F G H L : ℝ → ℝ → E} {f g : ℝ → ℝ → ℝ} {U V : ℝ → ℝ → ℂ}
variable {X : Correction.Fields} {t q x a b : ℝ} {j : ℕ}
variable {s y v r z : ℝ} {d : ℝ → ℝ}

theorem eliminate_frame {D Dq Dt a a' c g B u w z y zq zt b : ℂ}
    (m : w=D*z) (r : D*g=c) (l : B*D=Dt+a'*D-a*Dq)
    (e : Dq*z+D*zq=g*(u*w))
    (p : a'*z+a*zq-zt-y*z=c*(g*b*w+u*(g*(u*w)))) :
    Dt*z+D*zt=(B-y+a*g*u-c^2*(b+u^2))*w := by
  rw [←r] at p ⊢
  rw [m] at p e ⊢
  linear_combination -D*p - z*l + a*e

namespace Seed
variable (h : Seed X)
include h

theorem position_law (b : t<0) (q : ℝ) :
    (β X t q:ℂ)*tangent X t q - velocity X t q - (dilation X t:ℂ)*pos X t q =
      (factor X t:ℂ)*(logSlope X t q*Chart.stress X t q) := by
  have a := h.vector_law b.le q
  rw [h.stress_q_eq b,←mul_assoc,neg_mul,←Complex.ofReal_mul,h.grid_scale b] at a
  linear_combination -a

theorem differentiated (b : t<0) (q : ℝ) :
    (betaQ X t q:ℂ)*tangent X t q + (β X t q:ℂ)*second X t q -
      tangentT X t q - (dilation X t:ℂ)*tangent X t q =
    (factor X t:ℂ)*((gridQ X t q:ℂ)*slopeX X t q*Chart.stress X t q +
      logSlope X t q*((gridQ X t q:ℂ)*(logSlope X t q*Chart.stress X t q))) := by
  have a := ((((h.beta_first.space _ b q).ofReal_comp.mul (h.tan_q b.le q)).sub
    (h.velocity_first.space _ b q)).sub ((h.pos_q b.le q).const_mul (dilation X t:ℂ)))
  have c := ((h.slope_dx _ b q).mul (h.stress_dx _ b q)).const_mul (factor X t:ℂ)
  simpa only [Complex.real_smul] using a.unique
    (c.congr_of_eventuallyEq (Eventually.of_forall (h.position_law b)))

theorem stress_reduction (b : t<0) (q : ℝ) :
    logRate X t q - (advection X t q:ℂ)*logSlope X t q =
      (stretchRate X t q:ℂ) - (dilation X t:ℂ) -
        (factor X t:ℂ)^2*(slopeX X t q+logSlope X t q^2) := by
  apply mul_right_cancel₀ (h.stress_ne _ b q)
  have e := eliminate_frame (D:=(X.D t q:ℂ)) (Dq:=(metricQ X t q:ℂ))
    (Dt:=(metricT X t q:ℂ)) (B:=(stretchRate X t q:ℂ))
    (w:=Chart.stress X t q) (u:=logSlope X t q)
    (z:=tangent X t q) (g:=(gridQ X t q:ℂ)) (a:=(β X t q:ℂ))
    (a':=(betaQ X t q:ℂ)) (zq:=second X t q) (c:=(factor X t:ℂ)) (zt:=tangentT X t q) (y:=(dilation X t:ℂ))
    (b:=slopeX X t q) rfl
    (by rw [←Complex.ofReal_mul,h.grid_scale b])
    (by exact_mod_cast h.scale_rate b q) (h.stress_q_eq b q) (h.differentiated b q)
  rw [sub_mul,←h.stress_t_eq b,stressT,e,advection,Complex.ofReal_mul]
  ring

end Seed

end

/-! ## Conjugate principal part from the real trace cancellation -/

section
open MaterialPhase MaterialPhase.Chart
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F G H L : ℝ → ℝ → E} {f g : ℝ → ℝ → ℝ} {U V : ℝ → ℝ → ℂ}
variable {X : Correction.Fields} {t q x a b : ℝ} {j : ℕ}
variable {s y v r z : ℝ} {d : ℝ → ℝ}

theorem trace_elim {Y Z : ℂ} {a B : ℝ}
    (r : Y=(B:ℂ)-(a:ℂ)-Z) (e : Y+conj Y=(B:ℂ)) :
    Y=(a:ℂ)+conj Z ∧ B=2*(a+Z.re) := by
  rw [r,map_sub,map_sub,Complex.conj_ofReal,Complex.conj_ofReal] at e
  refine ⟨?_,?_⟩
  · rw [r]
    linear_combination e
  · have d := congrArg Complex.re e
    simp only [Complex.add_re,Complex.sub_re,Complex.ofReal_re,Complex.conj_re] at d
    linarith

def angularSpeed (X : Correction.Fields) := pull X (speed X)

def lowerFlux (X : Correction.Fields) (t x : ℝ) :=
  (dilation X t:ℂ) + (factor X t:ℂ)^2 * conj (ratio X t x ^ 2) +
    (angularSpeed X t x:ℂ)*ratio X t x

def speedRest (X : Correction.Fields) (t x : ℝ) :=
  angularSpeed X t x - 2*factor X t^2*(ratio X t x).re

def speedSource (X : Correction.Fields) (t x : ℝ) :=
  2*dilation X t - factorT X t/factor X t + 2*factor X t^2*(ratio X t x ^ 2).re

namespace Seed
variable (h : Seed X)
include h

theorem rate_formula (b : t<0) (q : ℝ) :
    logRate X t q - (advection X t q:ℂ)*logSlope X t q =
    (dilation X t:ℂ) + (factor X t:ℂ)^2*conj (slopeX X t q+logSlope X t q^2) := by
  have e := (trace_elim (h.stress_reduction b q) (h.trace_rate b q)).1
  rwa [map_mul,map_pow,Complex.conj_ofReal] at e

theorem stretch_formula (b : t<0) (q : ℝ) :
    stretchRate X t q = 2*(dilation X t+factor X t^2*
      ((slopeX X t q).re+(logSlope X t q^2).re)) := by
  have e := (trace_elim (h.stress_reduction b q) (h.trace_rate b q)).2
  rwa [←Complex.ofReal_pow,Complex.re_ofReal_mul,Complex.add_re] at e

theorem flux_formula (b : t<0) (x : ℝ) :
    ratioFlux X t x = (factor X t:ℂ)^2 * conj (ratioX X t x) + lowerFlux X t x := by
  have d := h.rate_formula b (backQ X t x)
  rw [map_add] at d
  dsimp only [ratioFlux,lowerFlux,ratioX,ratio,angularSpeed,pull,speed]
  rw [Complex.ofReal_sub]
  linear_combination d

theorem speed_equation : DQ (speedRest X) (speedSource X) := by
  intro t b x
  have e := h.dx_pull h.speed_dx t b x
  have y := ChartRecovery.real_derivative (h.ratio_first.space t b x)
  apply (e.sub (y.const_mul (2*factor X t^2))).congr_deriv
  dsimp only [speedSource,pull,velocityX,ratio,ratioX]
  rw [h.stretch_formula b]
  ring

theorem evolution :
    DQ (fun t x => (factor X t:ℂ)^2 * conj (ratioX X t x) + lowerFlux X t x) (ratioT X) := by
  intro t b x
  dsimp only
  rw [show (fun y => (factor X t:ℂ)^2 * conj (ratioX X t y) + lowerFlux X t y) =
    ratioFlux X t from (funext (h.flux_formula b)).symm]
  exact h.ratio_conservation t b x

end Seed

end

/-! ## A classical equation for the logarithmic derivative with a first-order flux -/

section
open MaterialPhase MaterialPhase.Chart
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F G H L : ℝ → ℝ → E} {f g : ℝ → ℝ → ℝ} {U V : ℝ → ℝ → ℂ}
variable {X : Correction.Fields} {t q x a b : ℝ} {j : ℕ}
variable {s y v r z : ℝ} {d : ℝ → ℝ}

def lowerX (X : Correction.Fields) (t x : ℝ) :=
  (factor X t:ℂ)^2*conj (2*ratio X t x*ratioX X t x) +
  (((pull X (velocityX X) t x:ℝ):ℂ)*ratio X t x + (angularSpeed X t x:ℂ)*ratioX X t x)

def ratioXX (X : Correction.Fields) (t x : ℝ) :=
  conj ((ratioT X t x - lowerX X t x)/(factor X t:ℂ)^2)

namespace Seed
variable (h : Seed X)
include h

theorem angular_speed : OnPast (angularSpeed X) := h.pull_cont h.speed_cont

theorem angular_period (b : t<0) : Function.Periodic (angularSpeed X t) (2*π) :=
  h.pull_periodic b (h.speed_period b)

theorem speed_rest : OnPast (speedRest X) :=
  h.angular_speed.sub (((OnPast.const 2).mul (h.cFactor.pow 2)).mul h.ratio_first.cont.re)

theorem lower_cont : OnPast (lowerFlux X) :=
  (h.dilation_cont.cast.add ((h.cFactor.cast.pow 2).mul
    (h.ratio_first.cont.pow 2).conjugate)).add (h.angular_speed.cast.mul h.ratio_first.cont)

theorem lowerX_cont : OnPast (lowerX X) :=
  ((h.cFactor.cast.pow 2).mul (((OnPast.const 2).mul h.ratio_first.cont).mul
    h.ratio_first.cq).conjugate).add
      (((h.pull_cont h.velocityX_cont).cast.mul h.ratio_first.cont).add
        (h.angular_speed.cast.mul h.ratio_first.cq))

theorem lower_x : DQ (lowerFlux X) (lowerX X) := by
  intro t b x
  have u := h.ratio_first.space _ b x
  have d := h.dx_pull h.speed_dx t b x
  apply ((((derivative_conj (u.pow 2)).const_mul ((factor X t:ℂ)^2)).const_add
    (dilation X t:ℂ)).add (d.ofReal_comp.mul u)).congr_deriv
  norm_num [lowerX,angularSpeed]

theorem second_cont : OnPast (ratioXX X) :=
  ((h.ratio_first.ct.sub h.lowerX_cont).div (h.cFactor.cast.pow 2)
    (fun _ b _ => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (h.factor_pos b).ne'))).conjugate

theorem ratio_xx : DQ (ratioX X) (ratioXX X) := by
  intro t b x
  have v := derivative_conj (((h.evolution t b x).sub (h.lower_x t b x)).div_const
    ((factor X t:ℂ)^2))
  apply v.congr_of_eventuallyEq
  refine Eventually.of_forall fun y => ?_
  have e : (factor X t:ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (h.factor_pos b).ne')
  simp only [Pi.sub_apply,add_sub_cancel_right,mul_div_cancel_left₀ _ e,starRingEnd_self_apply]

theorem classical (b : t<0) (x : ℝ) :
    ratioT X t x = (factor X t:ℂ)^2 * conj (ratioXX X t x) + lowerX X t x := by
  have e : (factor X t:ℂ)^2≠0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (h.factor_pos b).ne')
  rw [ratioXX,starRingEnd_self_apply,mul_div_cancel₀ _ e,sub_add_cancel]

end Seed

end

end ChartRegularity

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.speed_dx
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.norm_rate
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.grid_scale
#print axioms MigrationGeometry.Carrier.ChartRegularity.stress_square
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.stress_sq_t
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.stress_sq_q
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.trace_rate
#print axioms MigrationGeometry.Carrier.ChartRegularity.eliminate_frame
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.differentiated
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.stress_reduction
#print axioms MigrationGeometry.Carrier.ChartRegularity.trace_elim
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.flux_formula
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.speed_equation
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.evolution
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.lower_x
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.ratio_xx
#print axioms MigrationGeometry.Carrier.ChartRegularity.Seed.classical
