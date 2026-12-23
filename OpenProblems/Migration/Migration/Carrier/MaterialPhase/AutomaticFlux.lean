import Migration.Carrier.MaterialPhase.ShrinkingHistory

/-! # Remove independent joint smoothness and periodicity hypotheses on the flux -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MaterialPhase

section
open Correction SlowHeat
variable {Φ : Correction.Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}
open MaterialPhase.Chart Modulation
variable {U V : ℝ → ℝ → ℝ}
variable {τ : ℝ}

def timePart (U : ℝ → ℝ → ℝ) (t q : ℝ) := deriv (fun s => U s q) t

theorem SmoothPast.temporal (h : SmoothPast U) : SmoothPast (timePart U) := by
  intro t b q
  have l : ContDiffAt ℝ ∞ (Function.uncurry (fun w : ℝ × ℝ => fun s => U s w.2)) ((t,q),t) :=
    (h t b q).comp (f:=fun p : (ℝ × ℝ) × ℝ => (p.2,p.1.2)) ((t,q),t)
      (contDiffAt_snd.prodMk (contDiffAt_snd.comp _ contDiffAt_fst))
  exact (l.fderiv (g:=Prod.fst) (m:=∞) contDiffAt_fst (by simp)).clm_apply
    (contDiffAt_const (c:=(1:ℝ)))

theorem SmoothPast.derivative (c : SmoothPast U)
    (d : ∀ t<0, ∀ q, HasDerivAt (U t) (V t q) q) : SmoothPast V := by
  intro t b q
  apply (c.spatial t b q).congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto (t,q)).eventually (gt_mem_nhds b)] with w hw
  exact (d w.1 hw w.2).deriv.symm

theorem period_derivative
    (d : ∀ t<0, ∀ q, HasDerivAt (U t) (V t q) q)
    (p : Function.Periodic (U t) (2*π)) (b : t<0) :
    Function.Periodic (V t) (2*π) := by
  intro q
  rw [←(d t b _).deriv,←(d t b _).deriv,←deriv_comp_add_const,
    show (fun y => U t (y + 2*π)) = U t from funext p]

namespace Chart.Sound
variable (h : Sound Φ)
include h

theorem density (u : SmoothPast Φ.y) (v : SmoothPast Φ.b) : SmoothPast Φ.m := by
  have z : SmoothPast Φ.z := u.derivative (fun t b => h.laws.slope _ b.le)
  intro t b q
  have p : 0<1+2*Φ.b t q := by linarith [(h.valid.2 t b.le).2.2.1 q]
  exact ((contDiffAt_const.add (contDiffAt_const.mul
    (v _ b q))).sqrt p.ne').mul
    (((contDiff_sin.contDiffAt.comp (t,q) contDiffAt_snd).pow 2).add
      ((z _ b q).pow 2))

theorem flux_origin (b : t<0) : Φ.I t 0 = 3 * bq Φ t 0 * Φ.m t 0 := by
  have v := h.turn b.le sin_zero
  have e : β Φ t 0 = 3*bq Φ t 0 := by rw [bq,v]; ring
  exact (div_eq_iff (h.m_pos b.le 0).ne').mp e

theorem flux_eq (w : SmoothPast Φ.m) (b : t<0) (q : ℝ) :
    Φ.I t q = anti (timePart Φ.m) t q + 3 * bq Φ t 0 * Φ.m t 0 := by
  have d (x : ℝ) : HasDerivAt (Φ.I t - anti (timePart Φ.m) t) 0 x := by
    have i : timePart Φ.m t x = deriv (Φ.I t) x :=
      ((h.laws.mass _ b.le x).hasDerivAt (Iic_mem_nhds b)).deriv
    simpa only [i,sub_self] using
      (h.laws.current t b.le x).hasDerivAt.sub (w.temporal.anti_q b x)
  have e := is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt)
    (fun x => (d x).deriv) q 0
  rw [Pi.sub_apply,Pi.sub_apply,h.flux_origin b,
    show anti (timePart Φ.m) t 0 = 0 by simp [anti],sub_zero] at e
  exact sub_eq_iff_eq_add'.mp e

end Chart.Sound

end

/-! ## Automatic regularity and periodicity of the material flux -/

section
open Correction SlowHeat
variable {Φ : Correction.Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}
open MaterialPhase.Chart Modulation
variable {U V : ℝ → ℝ → ℝ}
variable {τ : ℝ}

namespace Chart.Sound
variable (h : Sound Φ)
include h

theorem flux_smooth (u : SmoothPast Φ.y) (v : SmoothPast Φ.b) : SmoothPast Φ.I := by
  have d := h.density u v
  have e : SmoothPast (bq Φ) := v.derivative (fun t b => h.strain b.le)
  intro t b q
  have a := (e.time b 0).comp (f:=Prod.fst) (t,q) contDiffAt_fst
  have m := (d.time b 0).comp (f:=Prod.fst) (t,q) contDiffAt_fst
  apply ((d.temporal.anti t b q).add ((contDiffAt_const (c:=(3:ℝ)) |>.mul a).mul m)
    ).congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto (t,q)).eventually (gt_mem_nhds b)] with w hw
  exact h.flux_eq d hw _

theorem flux_period (b : t<0) (s : Function.Periodic (Φ.b t) (2*π)) :
    Function.Periodic (Φ.I t) (2*π) := by
  obtain ⟨_,e⟩ := (h.valid.2 t b.le).2.2.2
  have z : Function.Periodic (Φ.z t) (2*π) :=
    period_derivative (U:=Φ.y) (V:=Φ.z) (fun t b => h.laws.slope t b.le)
      (fun q => (oval_eq (e.period q)).2) b
  have m : Function.Periodic (Φ.m t) (2*π) := by
    intro q
    rw [Correction.Fields.m,Correction.Fields.m,Correction.Fields.D,
      Correction.Fields.D,s q,sin_add_two_pi,z q]
  have a : Function.Periodic (bq Φ t) (2*π) :=
    period_derivative (U:=Φ.b) (V:=bq Φ) (fun _ u => h.strain u.le) s b
  have g : Function.Periodic (β Φ t) (2*π) := by
    intro q
    have j := a q
    rw [bq,bq,cos_add_two_pi] at j
    by_cases v : sin q=0
    · linarith [h.turn b.le v,show β Φ t (q+2*π) = 3*cos q * Φ.r t (q+2*π) from
        (h.turn b.le (by rw [sin_add_two_pi,v])).trans (by rw [cos_add_two_pi])]
    have y := h.laws.ratio t b.le (q+2*π)
    rw [s q,sin_add_two_pi,h.laws.ratio _ b.le q] at y
    rw [←mul_left_cancel₀ v y] at j
    linarith
  intro q
  have j := g q
  rw [β,β,m q] at j
  exact (div_left_inj' (h.m_pos b.le q).ne').mp j

theorem interior (u : SmoothPast Φ.y) (v : SmoothPast Φ.b)
    (s : ∀ t<0, Function.Periodic (Φ.b t) (2*π)) : Interior Φ :=
  ⟨h,u,v,h.flux_smooth u v,s,fun _ b => h.flux_period b (s _ b)⟩

end Chart.Sound

end

end MaterialPhase

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MaterialPhase.Chart.Sound.flux_eq
#print axioms MigrationGeometry.Carrier.MaterialPhase.SmoothPast.temporal
#print axioms MigrationGeometry.Carrier.MaterialPhase.Chart.Sound.interior
#print axioms MigrationGeometry.Carrier.MaterialPhase.Chart.Sound.flux_period
