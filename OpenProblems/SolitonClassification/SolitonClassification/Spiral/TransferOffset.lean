import SolitonClassification.Spiral.ReturningStress
import SolitonClassification.Ray.PhaseMass

/-! # Transport of the drift-subtracted impact through the whole return -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (mass density)

def referenceFlux (p : Input) (s : ℝ) := Frame.flux (travel p.1 p.2.1 p.2.2) s

theorem reference_c (s : ℝ) : Continuous (fun p : Input => referenceFlux p s) := by
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (a₀:=0) (μ:=volume) (s:=fun _ : Input => s)
    (f := fun (p : Input) (t : ℝ) => drift (travel p.1 p.2.1 p.2.2 t))
    (Frame.drift_continuous.comp travel_c) continuous_const

theorem Match.bounded_flux (e : Match z B p) (s : ℝ) :
    Tendsto (fun n => Frame.flux (z n).zoom s) atTop (𝓝 (Frame.flux (ice p) s)) := by
  have k := e.toFar.power (i:=4) (by decide)
  have v := (k.const_div_atTop 1).prodMk_nhds
    ((e.toFar.speed_zero.div_atTop k).prodMk_nhds e.seed)
  apply (((reference_c s).tendsto _).comp v).congr
  intro n
  exact congrArg (fun f => Frame.flux f s) (z n).zoom_eq.symm

def remnant (w : Arc L A q K) (t : ℝ) :=
  Frame.residual w.slow w.b w.zoom t

theorem Match.residual_limit (e : Match z B p) (s : ℝ) (k : 0≤s) :
    Tendsto (fun n => remnant (z n) s) atTop (𝓝 (impact (ice p s))) := by
  have m := e.inlet.drop_pos.trans_le (e.inlet.floor_le k)
  have i := (Frame.impact_c m).tendsto.comp (e.value s)
  have d := (e.toFar.slow_zero.mul e.toFar.speed_zero).mul (e.bounded_flux s)
  rw [zero_mul,zero_mul] at d
  unfold remnant Frame.residual
  simpa only [sub_zero,Function.comp_apply] using i.sub d

end

/-! ## Transport of the signed scattering coefficient to arbitrarily late fast times -/

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (mass density)

theorem Corridor.tail (h : Corridor w D T) (k : Budget (cap T) C)
    (p : 0<s) (j : s≤t) (l : t≤w.fast T) :
    |remnant w t-remnant w s| ≤ C*(D^2+2*D)/s :=
  k.tail h.pos w.system p j
    (fun _ i => h.stretch ⟨p.le.trans i.1,i.2.trans l⟩)

theorem Inlet.impact (h : Inlet q p) :
    Tendsto (fun t => Frame.impact (ice p t)) atTop (𝓝 h.coefficient) := h.limit

namespace Far
variable (e : Far z B)
include e

theorem late_tail (h : Inlet q p) (u : 0<T) (v : T<endTime)
    (l : Tendsto y atTop atTop) (j : ∀ᶠ n in atTop, y n ≤ (z n).fast T) :
    Tendsto (fun n => remnant (z n) (y n)) atTop (𝓝 h.coefficient) := by
  obtain ⟨D,d,g⟩ := e.corridor u v
  obtain ⟨C,k⟩ := Frame.budgets (M:=cap T) (by linarith only [cap_size u])
  rw [Metric.tendsto_nhds]
  intro ε a
  have b : 0<ε/3 := by positivity
  obtain ⟨s,r,f,c⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).const_div_atTop (C*(D^2+2*D)) |>.eventually_lt_const b).and
      (Metric.tendsto_nhds.mp h.impact _ b))).exists
  filter_upwards [g,j,l.eventually (eventually_ge_atTop s),
    Metric.tendsto_nhds.mp ((e.matched h).residual_limit s r.le) _ b] with n w i m h₁
  have pt : dist (remnant (z n) (y n)) (remnant (z n) s) < ε/3 := by
    rw [Real.dist_eq]
    exact (w.tail k r m i).trans_lt f
  exact lt_of_le_of_lt (dist_triangle _ (remnant (z n) s) _) (by
    linarith only [pt,(dist_triangle (remnant (z n) s) (impact (ice p s)) h.coefficient),h₁,c])

theorem drift_removed (h : Inlet q p) (u : 0<t) (v : t<endTime)
    (l : Tendsto y atTop (𝓝 t)) :
    Tendsto (fun n => remnant (z n) ((z n).fast (y n))) atTop (𝓝 h.coefficient) := by
  obtain ⟨T,i,k⟩ := exists_between v
  apply e.late_tail h (u.trans i) k
  · apply tendsto_atTop_mono' _ _ (e.long (_root_.half_pos u))
    filter_upwards [l.eventually_const_lt (half_lt_self u)] with n h
    exact mul_le_mul_of_nonneg_left h.le (z n).fast_pos.le
  · filter_upwards [l.eventually_lt_const i] with n h
    exact mul_le_mul_of_nonneg_left h.le (z n).fast_pos.le

end Far

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.Match.residual_limit
#print axioms ClosedSimilarity.Limits.Spiral.Far.late_tail
#print axioms ClosedSimilarity.Limits.Spiral.Far.drift_removed
