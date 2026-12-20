import SolitonClassification.Sheets.LocalCrossing

/-! # A local sign change supplies the root for either determinant estimate -/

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

structure Leading (f g : ℕ → Track) (t : ℝ) (I : Set ℝ) (A B Y : ℝ → ℝ) : Prop where
  near : I∈𝓝 t
  fx : Near (fun n => (f n).X) A I
  gx : Near (fun n => (g n).X) B I
  fy : Near (fun n => (f n).Y) Y I
  gy : Near (fun n => (g n).Y) Y I
  rise : StrictMonoOn Y I
  root : A t+B t=0
  sign : StrictMonoOn (fun x => A x+B x) I

variable {f g : ℕ → Track} {I J : Set ℝ} {A B Y : ℝ → ℝ} {t : ℝ}

theorem Leading.stable (h : Leading f g t I A B Y)
    (k : J∈𝓝 t) (s : ∀ᶠ n in atTop, ∀ l r, t∈Ioo l r → Icc l r ⊆ J →
      Regular (f n) (Icc l r) ∧ Regular (g n) (Icc l r) ∧
      ∀ a∈Icc l r, ∀ b∈Icc l r, Hit (f n) (g n) a b → SimpleAt (f n) (g n) (Icc l r) a b) :
    Stable f g t := by
  intro U w
  obtain ⟨l,r,i,j⟩ := small_box (inter_mem w (inter_mem h.near k))
  have x := j.trans (inter_subset_right ..)
  have y := x.trans (inter_subset_left ..)
  have z := s.mono fun _ o => o l r i (x.trans (inter_subset_right ..))
  have a : Paired f g A B Y (Icc l r) :=
    ⟨fun a m => h.fx a (y m),fun a m => h.gx a (y m),
     fun a m => h.fy a (y m),fun a m => h.gy a (y m),h.rise.mono y,
     z.mono fun _ p => ⟨p.1,p.2.1⟩⟩
  exact ⟨l,r,i,j.trans (inter_subset_left ..),
    ((a.persist i h.root (h.sign.mono y)).and z).mono fun _ p => ⟨p.1,p.2.2.2⟩⟩

structure Increasing (f : Track) (I : Set ℝ) : Prop where
  dx : Differentiable ℝ f.X
  dy : Differentiable ℝ f.Y
  x : ∀ a∈I, 0<deriv f.X a
  y : ∀ a∈I, 0<deriv f.Y a

theorem Increasing.secants {z : Track} (h : Increasing z I)
    {a b : ℝ} (k : Convex ℝ I) (u : a∈I) (v : b∈I) :
    0<rate z.X a b ∧ 0<rate z.Y a b := by
  obtain ⟨t,j,e⟩ := rate_point h.dx k u v
  obtain ⟨w,l,d⟩ := rate_point h.dy k u v
  rw [e,d]
  exact ⟨h.x _ j,h.y _ l⟩

end LocalArc

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.LocalArc.Leading.stable
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.LocalArc.Increasing.secants
