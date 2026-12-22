import Migration.Carrier.Macro.SignPair

/-! # Free-end uniqueness by a moving energy, without rectifying the space variable -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macro

variable {a b M T L s t : ℝ} {c : ℝ → ℝ → ℝ}

variable {f h : Field a b} {i j : ℝ}

/-- A complex two-component system. The two signs are independent.
Only a pointwise estimate on the lower order terms is required. -/
theorem free_ends (g : Reciprocal a b M T L c)
    (u : i^2=1) (v : j^2=1) (l : LowerTerms c M i j f h)
    (ht : t ∈ Icc a b) (x : ℝ) : f.u t x = 0 ∧ h.u t x = 0 := by
  rcases ht.1.eq_or_lt with p | p
  · rw [← p]
    exact ⟨f.left x,h.left x⟩
  rcases ht.2.eq_or_lt with q | q
  · rw [q]
    exact ⟨f.right x,h.right x⟩
  let k := growth M T L
  have t0 : t ∈ Ioo a b := ⟨p,q⟩
  apply mass_zero g t0
  apply rigidity (E:=f.en g i+h.en g j) (D:=f.dt g i+h.dt g j)
    (V:=f.dx i L k + h.dx j L k) (W:=f.fl i L k + h.fl j L k)
    (ht.1.trans ht.2) g.growth_pos ((f.en_cont g i).add (h.en_cont g j))
    ((f.dt_cont g i).add (h.dt_cont g j))
    ((f.dx_cont i L k).add (h.dx_cont j L k)) (mass_cont g f h)
    (fun z _ r => (f.fl_d i L k z r).add (h.fl_d j L k z r))
    (fun z _ r => congrArg₂ (· + ·) (f.fl_periodic i L k z r) (h.fl_periodic j L k z r))
    (fun z hz r => (f.en_d g i hz r).add (h.en_d g j hz r))
    (fun z hz r => paired_lower g u v l hz r) _ _ _ t0
  · exact fun z hz r => mul_nonneg (g.pos z hz r).le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · intro r
    simp only [Pi.add_apply,f.en_end g i f.left,h.en_end g j h.left,add_zero]
  · intro r
    simp only [Pi.add_apply,f.en_end g i f.right,h.en_end g j h.right,add_zero]

end Macro

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macro.free_ends
