import LengthGrowth.Winding.Realization

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Winding
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open LengthGrowth.RotatingFront.Rows.Join
open MeasureTheory

variable {a : Profile} {C R B η : ℝ} {l : ℝ → ℝ} {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
variable {Y : ℝ → ℝ → ℝ}

/-- Physical time includes the unit restart used for joint smoothness. -/
def clock (t : ℝ) := loopClock (t+1)
def scale (t : ℝ) := loopScale (t+1)
def stretch (l : ℝ → ℝ) (t : ℝ) := l (clock t)

def carried (l : ℝ → ℝ) (W : LoopData) (Y : ℝ → ℝ → ℝ) (t u : ℝ) :=
  (scale t:ℂ) * whole l W (clock t) (Y (t+1) u)

theorem scale_eq {t : ℝ} (ht : 0 ≤ t) :
    scale t = (Real.exp 2 + 2 + 2*t)^((1:ℝ)/4) := by
  rw [scale,loopScale_eq (by linarith : 0 ≤ t+1)]
  congr 1
  ring

theorem scale_pos (t : ℝ) : 0 < scale t := loopScale_pos _

theorem clock_pos {t : ℝ} (ht : 0 ≤ t) : 0 < clock t :=
  loopClock_pos (add_nonneg ht zero_le_one)

theorem clock_top : Tendsto clock atTop atTop := by
  have h : Tendsto (fun t : ℝ => 2*(t+1)) atTop atTop :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_id).const_mul_atTop (by norm_num)
  exact (Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_left atTop (Real.exp 2) h)).atTop_div_const (by norm_num)

theorem clock_cont : ContinuousOn clock (Ici (0:ℝ)) := by
  have hc : Continuous (fun t : ℝ => Real.exp 2 + 2*(t+1)) := by fun_prop
  exact (hc.continuousOn.log (fun t ht => by
    have hp : 0 ≤ t := ht
    positivity)).div_const _

theorem carried_eq (l : ℝ → ℝ) (W : LoopData) (Y : ℝ → ℝ → ℝ) (t : ℝ) :
    position (relabel (physX l W) Y) (relabel (physY l W) Y) (t+1) =
    carried l W Y t := by
  funext u
  unfold position relabel physX physY carried whole position scale clock
  push_cast
  ring

namespace Evolution

variable (h : Evolution a C R B η l W Q)
include h

theorem family (hy : Labels Y) :
    Family a.k (body a) C scale (stretch l) (fun t => B * Real.exp (-η * clock t))
      (carried l W Y) (fun t => segment l W (clock t)) (fun t => tangent l W (clock t))
      (fun t => W (clock t) 0) (fun t => relSpeed (physSpeed l) Y (t+1)) := by
  obtain ⟨h₁,h₂,h₃⟩ := h.limits
  refine ⟨h.profile_end,continuous_iff_continuousAt.mpr (fun s => (a.dk s).continuousAt),
    excursion h.initial,fun t ht => h.approximate (clock_pos ht).le,?_,?_,
    h₁.comp clock_top,h₂.comp clock_top,h₃.comp clock_top⟩
  · intro t ht
    exact (h.copies (clock_pos ht)).label_image
      (labels_change hy (add_nonneg ht zero_le_one)) (scale_pos t)
  · intro t ht f hf
    have hv : 0 < physSpeed l (t+1) :=
      mul_pos (scale_pos _) (zero_lt_one.trans_le (h.flow.lower _))
    exact (h.copies (clock_pos ht)).label_mean
      (labels_change hy (add_nonneg ht zero_le_one)) (scale_pos t) hv hf

theorem effects (hy : Labels Y) :
    let Z := fun t => position (relabel (physX l W) Y) (relabel (physY l W) Y) (t+1)
    Distribution scale (stretch l) Z (fun t => relSpeed (physSpeed l) Y (t+1)) ∧
    Oscillation scale Z := by
  dsimp only
  simp_rw [carried_eq]
  exact ⟨(h.family hy).distribution, (h.family hy).oscillation h.initial
    (h.flow.length.comp_continuousOn clock_cont) (fun t ht =>
      (h.copies (clock_pos ht)).horizontal
        (labels_change hy (add_nonneg ht zero_le_one)) (scale_pos t))⟩

end Evolution

end LengthGrowth.Winding
#print axioms LengthGrowth.Winding.scale_eq
#print axioms LengthGrowth.Winding.clock_top
#print axioms LengthGrowth.Winding.carried_eq
#print axioms LengthGrowth.Winding.Evolution.family
#print axioms LengthGrowth.Winding.Evolution.effects
