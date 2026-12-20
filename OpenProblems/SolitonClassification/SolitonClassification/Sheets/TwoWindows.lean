import SolitonClassification.Sheets.HalfPrepared

/-! # The whole-wave law and opposite offset at a curvature zero -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

open Branch
namespace Selected.Family

namespace Sheets
open Cycles Cycles.Discrete Reflection SlowStress Mirror
variable {θ : ℝ} {z : Frame} {J K : Window}
    {c : ℕ → ℝ} {p : ℕ → Defects}

structure Windows (θ : ℝ) (z : Frame) (J K : Window) : Prop where
  zero : Zero θ
  height : 0<z.1.2
  first : Prepared θ span z J
  second : Prepared (θ+span) span z K

def combined (J K : Window) (p : ℕ → Defects) (c : ℕ → ℝ) :=
  after (halfMap K p c) (halfMap J p c)

def tangentStep (z : Frame) := halfVelocity z+halfVelocity z

def variationStep (z : Frame) := fderiv ℝ halfVelocity z+fderiv ℝ halfVelocity z

def localDifference (J K : Window) (z : Frame) :=
  (1/2:ℝ) • (response J (0:Defects) z-response K (0:Defects) z)

theorem two_windows (k : Zero θ) (h : 0<z.1.2) : ∃ J K, Windows θ z J K := by
  obtain ⟨J,a⟩ := window_exists h θ span
  obtain ⟨K,b⟩ := window_exists h (θ+span) span
  exact ⟨_,_,k,h,a,b⟩

variable (w : Windows θ z J K) (l : Tendsto c atTop atTop) (t : Tendsto p atTop (𝓝 0))
include w l t

theorem Windows.pulse : Pulse (combined J K p c) z c (tangentStep z) (variationStep z) :=
  (Prepared.half_pulse w.zero.next w.height w.second l t).comp
    (Prepared.half_pulse w.zero w.height w.first l t)

theorem Windows.local_offset {x y : ℕ → Frame} (b : Tendsto x atTop (𝓝 z))
    (d : Tendsto (fun n => c n^2 • pairDiff (x n) (y n) (combined J K p c n (x n)))
      atTop (𝓝 ((1/4:ℝ) • variationStep z (tangentStep z)))) :
    Tendsto (fun n => c n^2 • (halfMap J p c n (x n)-y n))
      atTop (𝓝 (localDifference J K z)) := by
  refine opposite_offset (LocalStep.smooth w.first) (LocalStep.smooth w.second) ?_ l t b
    (Prepared.half_pulse w.zero w.height w.first l t)
    (Prepared.half_pulse w.zero.next w.height w.second l t) d
  filter_upwards [Prepared.same_base w.zero w.height w.first,
    Prepared.same_base w.zero.next w.height w.second] with u i j
  exact i.trans j.symm
end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Windows.pulse
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.Windows.local_offset
