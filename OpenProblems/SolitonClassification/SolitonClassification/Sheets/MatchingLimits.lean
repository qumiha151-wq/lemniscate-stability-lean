import SolitonClassification.Sheets.GraphMeeting

/-! # Compact stability of a sign test on a matched ordinate -/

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

namespace LocalArc

def Near (u : ℕ → ℝ → ℝ) (U : ℝ → ℝ) (I : Set ℝ) :=
  ∀ t∈I, Tendsto (fun z : ℕ × ℝ => u z.1 z.2) (atTop ×ˢ 𝓝 t) (𝓝 (U t))

structure Paired (f g : ℕ → Track) (A B Y : ℝ → ℝ) (I : Set ℝ) : Prop where
  fx : Near (fun n => (f n).X) A I
  gx : Near (fun n => (g n).X) B I
  fy : Near (fun n => (f n).Y) Y I
  gy : Near (fun n => (g n).Y) Y I
  rise : StrictMonoOn Y I
  reg : ∀ᶠ n in atTop, Regular (f n) I ∧ Regular (g n) I

theorem Near.point {u : ℕ → ℝ → ℝ} {U : ℝ → ℝ} {I : Set ℝ} {a : ℝ}
    (h : Near u U I) (k : a∈I) :
    Tendsto (fun n => u n a) atTop (𝓝 (U a)) :=
  (h a k).comp (tendsto_id.prodMk tendsto_const_nhds)

variable {f g : ℕ → Track} {A B Y : ℝ → ℝ} {I : Set ℝ} {a : ℝ}

theorem Paired.on_fiber (h : Paired f g A B Y I) (i : IsCompact I)
    (u : a∈I) {P : ℝ → Prop} (p : ∀ᶠ x in 𝓝 (A a+B a), P x) :
    ∀ᶠ n in atTop, ∀ t∈I, (g n).Y t=(f n).Y a → P ((f n).X a+(g n).X t) := by
  apply compact_event i
  intro t m
  by_cases v : t=a
  · subst t
    exact ((((h.fx.point u).comp tendsto_fst).add (h.gx a u)).eventually p).mono
      fun _ q _ => q
  have r := h.rise.injOn.ne m u v
  have e := ((h.gy t m).sub ((h.fy.point u).comp tendsto_fst)).eventually_ne
    (sub_ne_zero.mpr r)
  filter_upwards [e] with z w
  exact fun k => (w (sub_eq_zero.mpr k)).elim

end LocalArc

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.LocalArc.Paired.on_fiber
