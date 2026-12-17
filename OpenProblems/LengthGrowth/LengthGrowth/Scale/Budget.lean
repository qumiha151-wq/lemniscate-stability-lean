import LengthGrowth.Scale.Densities

/-! Flux across a moving arclength period and the integrated balance. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Scale
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem time_shift {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {m : Motion V} {S t : ℝ} (h : Flow m S) (ht : t ∈ Ioo 0 S)
    {f g a : ℝ → ℝ → G} (cg : Joint g)
    (ds : ∀ u ∈ Ioo 0 S, ∀ y, HasDerivAt (f u) (g u y) y)
    (dt : ∀ x, HasDerivAt (fun s => f s x) (a t x) t)
    (pe : ∀ u ∈ Ioo 0 S, Function.Periodic (f u) (m.L u))
    (x : ℝ) : a t (x+m.L t) = a t x - m.Lt t • g t x := by
  have l : HasDerivAt (fun s => x+m.L s) (m.Lt t) t := (h.l t ht).const_add x
  have q := trace (f:=f) ht (h.cl.const_add x) l cg ds (dt (x+m.L t))
  have w := (dt x).unique (q.congr_of_eventuallyEq (by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    exact (pe u hu x).symm))
  change a t x = a t (x+m.L t) + m.Lt t • g t (x+m.L t) at w
  rw [periodic_d (pe t ht) (ds t ht)] at w
  exact eq_sub_of_add_eq w.symm

namespace Flow
variable [CompleteSpace V] {m : Motion V} {S t : ℝ} (h : Flow m S)
    (ht : t ∈ Ioo 0 S)
include h ht

theorem rate_jump (x : ℝ) :
    m.rate t (x+m.L t) = (m.rate t x).transport ((m.p t).slope x) (m.Lt t) := by
  have e := time_shift h ht (f:=fun s y => ((m.p s).read y).A)
    (g:=fun s y => ((m.p s).slope y).A) (a:=fun s y => (m.rate s y).A)
    h.sound_s.a (fun u hu y => ((h.active hu).step y).a)
    (fun y => (h.step_t t ht y).a)
    (fun u hu => avg_periodic (h.active hu).pe ρ) x
  have b := time_shift h ht (f:=fun s y => ((m.p s).read y).B)
    (g:=fun s y => ((m.p s).slope y).B) (a:=fun s y => (m.rate s y).B)
    h.sound_s.b (fun u hu y => ((h.active hu).step y).b)
    (fun y => (h.step_t t ht y).b)
    (fun u hu => avg_periodic (h.active hu).pT ρ) x
  have u := time_shift h ht (f:=fun s y => ((m.p s).read y).U)
    (g:=fun s y => ((m.p s).slope y).U) (a:=fun s y => (m.rate s y).U)
    h.sound_s.u (fun s hs y => ((h.active hs).step y).u)
    (fun y => (h.step_t t ht y).u)
    (fun s hs => avg_periodic (h.active hs).pR ρ) x
  have c := time_shift h ht (f:=fun s y => ((m.p s).read y).C)
    (g:=fun s y => ((m.p s).slope y).C) (a:=fun s y => (m.rate s y).C)
    h.sound_s.c (fun s hs y => ((h.active hs).step y).c)
    (fun y => (h.step_t t ht y).c)
    (fun s hs => avg_periodic (h.active hs).pR ρ₁) x
  rw [smul_eq_mul] at e
  unfold Data.transport
  rw [← e,← b,← u,← c]

end Flow

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
namespace Flow
variable [CompleteSpace V] {m : Motion V} {S : ℝ} (h : Flow m S)
include h

variable {t : ℝ} (ht : t ∈ Ioo 0 S)
include ht

theorem pP (x : ℝ) :
    (m.p t).P₀ (x+m.L t) = (m.p t).P₀ x - m.Lt t * ((m.p t).read x).A := by
  have g := h.active ht
  rw [show (m.p t).P₀ x - m.Lt t * ((m.p t).read x).A =
    avg ρ ((m.p t).transportE (m.Lt t)) x from ((h.gauge ht).weightedE cρ x _).symm]
  apply intervalIntegral.integral_congr
  intro u _
  simp only [add_sub_right_comm x (m.L t),Arc.transportE,g.pφ (x-u),g.pe (x-u),h.jump ht]

theorem pQ (x : ℝ) :
    (m.p t).Q₀ (x+m.L t) = (m.p t).Q₀ x - m.Lt t • ((m.p t).read x).B := by
  have g := h.active ht
  rw [show (m.p t).Q₀ x - m.Lt t • ((m.p t).read x).B =
    avg ρ ((m.p t).transportT (m.Lt t)) x from ((h.gauge ht).weightedT cρ x _).symm]
  apply intervalIntegral.integral_congr
  intro u _
  simp only [add_sub_right_comm x (m.L t),Arc.transportT,Arc.Xv,g.pT (x-u),g.pF (x-u),h.jump ht]

theorem current_jump (x : ℝ) :
    m.current t (x+m.L t) = m.current t x - m.Lt t * metricDensity (m.p t) x := by
  rw [Motion.current,(h.active ht).periodic,h.rate_jump ht,h.pP ht,h.pQ ht,Data.flux_move]
  rfl

end Flow

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
namespace Flow
variable {m : Motion V} {S : ℝ} (h : Flow m S)
include h

theorem integrated {I : Density V} {u : ℝ → ℝ → ℝ} {t : ℝ} (ht : t ∈ Ioo 0 S)
    (ci : Joint (fun r => I (m.p r))) (cu : Joint u)
    (di : ∀ r ∈ Ioo 0 S, ∀ x, HasDerivAt (fun s => I (m.p s) x) (u r x) r)
    {F w : ℝ → ℝ} (cw : Continuous w)
    (ds : ∀ x, HasDerivAt F (u t x-w x) x)
    (jump : F (m.L t) = F 0 - m.Lt t * I (m.p t) (m.L t)) :
    HasDerivAt (m.total I) (∫ x in (0:ℝ)..m.L t, w x) t := by
  apply (moving ht h.cl (h.l t ht) ci cu di).congr_deriv
  have b := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=m.L t)
    (fun x _ => ds x) (((right cu t).sub cw).intervalIntegrable ..)
  rw [intervalIntegral.integral_sub ((right cu t).intervalIntegrable ..)
    (cw.intervalIntegrable ..),jump] at b
  rw [smul_eq_mul]
  linarith only [b]

theorem budget [CompleteSpace V] {t : ℝ} (ht : t ∈ Ioo 0 S) :
    HasDerivAt (m.total metricDensity) (-(∫ x in (0:ℝ)..m.L t, m.pay t x)) t := by
  rw [← intervalIntegral.integral_neg]
  apply h.integrated ht h.jointI h.jointIt h.time_density (F:=m.current t)
    (w:=fun x => -m.pay t x) (right h.jointPay t).neg
  · intro x
    apply (h.space_flux ht x).congr_deriv
    unfold Motion.pay
    ring
  · have d := h.current_jump ht 0
    rw [zero_add] at d
    have i := (h.active ht).pI 0
    rw [zero_add] at i
    rwa [i]

end Flow

end

end LengthGrowth.Scale
