import Migration.Carrier.RestartLimits

/-! # Putting the cell approximation, image gap and smooth restarts together -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Gap
open Repeat
variable {v : ℂ} {X Y U V : ℝ → ℂ} {a b c r B : ℝ}
variable {F : ℕ → ℝ → ℝ → ℂ} {R τ : ℕ → ℝ}

/-- The hypotheses on the trajectories contain no gap, embedding, energy growth
or length estimate for their actual initial slices. -/
theorem smooth_selection {D : ℕ → ℝ → ℂ} {η : ℕ → ℝ} {C : ℝ}
    (h : Start U D C η) (u : ‖v‖ = 1) (w : Continuous V)
    (g : B*(length U/drift) < gap v U V)
    (d : ∀ᶠ n in atTop, ContDiff ℝ 2 (D n))
    (k : ∀ᶠ n in atTop, Second (deriv U) D n (η n))
    (z : ∀ᶠ n in atTop, Slab (R n) (F n))
    (i : ∀ᶠ n in atTop, F n 0 = Repeat.normalize n (D n))
    (j : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, Near (F n (R n)) V δ) :
    ∃ r a τ, 0 < a ∧ Selected F R τ v r B a (length U/drift) (Repeat.coefficient (deriv U)) := by
  have m : Match (deriv U) D := by
    apply match_of_errors (h.ref.reg.continuous_deriv le_rfl) h.ref.regular d h.err
    filter_upwards [h.fit,k] with n t e
    refine ⟨fun s _ => ?_,e⟩
    simpa only [mul_div_cancel_left₀ _ t.pos.ne'] using t.slope (n*s)
  obtain ⟨r,a,p,l⟩ := h.margin u w g
  have y : ∀ᶠ n in atTop, Window v r B a (F n 0) (F n (R n)) := by
    filter_upwards [l,z,i,j a p] with n b c q f
    rw [q]
    exact b _ (trace c.reg (right_mem_Icc.mpr c.pos.le)).continuous f
  obtain ⟨τ,s⟩ := restart_limits m.positive z y
    (h.length.congr' (i.mono fun _ b => congrArg length b.symm))
    (m.energy_limit.congr' (i.mono fun _ b => by simp only [b]))
  exact ⟨r,a,τ,p,s⟩

end Gap

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Gap.smooth_selection
