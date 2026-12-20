import SolitonClassification.Ray.ContactGraph

/-! # Uniqueness of the stopped time from strict transversality of the squared coordinate -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

namespace Window
variable {X : Type} {u : X → ℝ → ℝ} {a B : ℝ} {R : X → ℝ} {x : X} {t : ℝ}

theorem rises {f : ℝ → ℝ} {r d : ℝ} (p : 0<d) (v : HasDerivAt f d t) (i : t<r) :
    ∃ y∈Ioc t r, f t<f y := by
  have s := v.tendsto_slope_zero_right.eventually (lt_mem_nhds p)
  have h : ∀ᶠ z in 𝓝[>] (0:ℝ), z<r-t :=
    (gt_mem_nhds (sub_pos.mpr i) : ∀ᶠ z in 𝓝 (0:ℝ), z<r-t).filter_mono nhdsWithin_le_nhds
  obtain ⟨z,a,b,c⟩ := (s.and (h.and (show ∀ᶠ z in 𝓝[>] (0:ℝ), 0<z from self_mem_nhdsWithin))).exists
  change 0<z⁻¹*(f (t+z)-f t) at a
  exact ⟨t+z,⟨by linarith,by linarith⟩,sub_pos.mp (pos_of_mul_pos_right a (inv_pos.mpr c).le)⟩

def Outward (u : X → ℝ → ℝ) (a B : ℝ) (R : X → ℝ) (x : X) :=
  ∀ t, Hit u a B R x t → t<R x →
    ∃ d, 0<d ∧ HasDerivAt (fun s => u x s^2) d t

theorem Outward.last (h : Outward u a B R x) (i : Hit u a B R x t)
    {r : ℝ} (v : r≤R x) (l : Safe u a B x r) : r≤t := by
  by_contra! p
  have j := p.trans_le v
  have e := i.2.2.resolve_left j.ne
  obtain ⟨d,b,k⟩ := h t i j
  obtain ⟨y,w,q⟩ := rises b k p
  have f := l y ⟨i.1.1.trans w.1.le,w.2⟩
  have g := pow_le_pow_left₀ (abs_nonneg _) (f.trans e.ge) 2
  rw [sq_abs,sq_abs] at g
  exact g.not_gt q

theorem Outward.unique (h : Outward u a B R x) (i : Hit u a B R x t)
    {r : ℝ} (v : Hit u a B R x r) : t=r :=
  le_antisymm (h.last v i.1.2 i.2.1) (h.last i v.1.2 v.2.1)

end Window

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Window.Outward.unique
