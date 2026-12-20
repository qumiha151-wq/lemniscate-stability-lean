import SolitonClassification.Sheets.CrossingCriterion

/-! # Stable transverse intersections including a cubic limiting contact -/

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

variable {f g : ℕ → Track} {I J : Set ℝ} {A B Y : ℝ → ℝ} {t : ℝ}

theorem Leading.regular (h : Leading f g t I A B Y)
    (k : J∈𝓝 t) (s : ∀ᶠ n in atTop, Increasing (f n) J ∧ Increasing (g n) J) :
    Stable f g t := by
  apply h.stable k
  filter_upwards [s] with n p l r _ j
  have a : Increasing (f n) (Icc l r) :=
    ⟨p.1.dx,p.1.dy,fun x i => p.1.x _ (j i),fun x i => p.1.y _ (j i)⟩
  have b : Increasing (g n) (Icc l r) :=
    ⟨p.2.dx,p.2.dy,fun x i => p.2.x _ (j i),fun x i => p.2.y _ (j i)⟩
  have m := convex_Icc (𝕜:=ℝ) l r
  refine ⟨⟨a.dx.continuous,a.dy.continuous,strict_rise a.dy m a.y⟩,
    ⟨b.dx.continuous,b.dy.continuous,strict_rise b.dy m b.y⟩,?_⟩
  intro x hx y hy e
  apply e.simple hx hy
  intro u hu v hv
  obtain ⟨a₁,a₂⟩ := a.secants m hx hu
  obtain ⟨b₁,b₂⟩ := b.secants m hy hv
  exact add_pos (mul_pos a₁ b₂) (mul_pos b₁ a₂)

theorem Leading.flat (h : Leading f g 0 I A B Y)
    {H : ℕ → ℝ} {q c C : ℝ} (v : 0<c) (w : 0<C) (j : ∀ n, 0<H n)
    (k : J∈𝓝 (0:ℝ)) (s : ∀ᶠ n in atTop,
      Control (f n) J c C (H n)⁻¹ ∧ Control (g n) J c C (H n)⁻¹)
    (z : q≠0) (d : Tendsto (fun n => H n*((f n).X 0+(g n).X 0)) atTop (𝓝 q)) :
    Stable f g 0 := by
  let R := C*(threshold c C+1)
  have x : 0 < |q| := abs_pos.mpr z
  have y : ∀ᶠ a : ℝ in 𝓝 0, R*|a| < |q|/4 := by
    exact ((show Continuous (fun a : ℝ => R*|a|) by fun_prop).tendsto 0).eventually
      (gt_mem_nhds (show R*|0| < |q|/4 by simp [x]))
  apply h.stable (inter_mem k y)
  filter_upwards [s,d.abs.eventually (lt_mem_nhds (show |q|/2 < |q| by linarith))]
    with n p u l r i e
  have a := p.1.mono (e.trans (inter_subset_left ..))
  have b := p.2.mono (e.trans (inter_subset_left ..))
  have m := convex_Icc (𝕜:=ℝ) l r
  refine ⟨a.regular v m,b.regular v m,?_⟩
  intro α hα β hβ tr
  apply tr.flat a b v w (inv_pos.mpr (j n)) m (Ioo_subset_Icc_self i) hα hβ
  rw [←div_eq_mul_inv,div_lt_iff₀ (j n)]
  change |q|/2 < |H n*((f n).X 0+(g n).X 0)| at u
  rw [abs_mul,abs_of_pos (j n)] at u
  change R*(|α| + |β|) < _
  rw [mul_add]
  have x₁ : R*|α| < |q|/4 := (e hα).2
  have x₂ : R*|β| < |q|/4 := (e hβ).2
  linarith

end LocalArc

end Sheets

end Selected.Family

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.LocalArc.Leading.regular
#print axioms ClosedSimilarity.Limits.Selected.Family.Sheets.LocalArc.Leading.flat
