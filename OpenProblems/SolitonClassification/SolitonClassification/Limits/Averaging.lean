import SolitonClassification.Limits.DerivativeLimit

/-! # A local averaging theorem with variable amplitude and clock -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

structure Clock (x : ℝ) where
  g : ℕ → ℝ → ℝ
  speed : ℕ × ℝ → ℝ
  scale : ℕ → ℝ
  b : ℝ
  bp : 0<b
  fast : Tendsto scale atTop atTop
  dg : ∀ᶠ p in focus x, HasDerivAt (g p.1) (speed p) p.2
  rate : Tendsto (fun p => speed p/scale p.1) (focus x) (𝓝 b)

namespace Clock
variable {x : ℝ} (c : Clock x)

def sub (c : Clock x) (u : ℂ) (G : ℝ → ℂ) (n : ℕ) (t : ℝ) :=
  ((c.scale n)⁻¹:ℝ) • (u/c.b * G (c.g n t))

theorem vanishes {G : ℝ → ℂ} (bd : ∃ B, ∀ s, ‖G s‖≤B) (u : ℂ) (t : ℝ) :
    Tendsto (fun n => c.sub u G n t) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := bd
  have z := (tendsto_inv_atTop_zero.comp c.fast).ofReal
  rw [Complex.ofReal_zero] at z
  simp only [sub,Complex.real_smul]
  apply z.zero_mul_isBoundedUnder_le
  apply isBoundedUnder_of_eventually_le (a:=‖u/c.b‖*B)
  exact Eventually.of_forall fun n => by
    dsimp only [Function.comp_apply]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)

theorem derivative {G Z : ℝ → ℂ} {m : ℂ}
    (d : ∀ s, HasDerivAt G (Z s-m) s) (u : ℂ) :
    ∀ᶠ p in focus x, HasDerivAt (c.sub u G p.1)
      (u/c.b*(↑(c.speed p/c.scale p.1):ℂ)*(Z (c.g p.1 p.2)-m)) p.2 := by
  filter_upwards [c.dg] with p h
  apply ((((d _).scomp p.2 h).const_mul (u/c.b)).const_smul
    (c.scale p.1)⁻¹).congr_deriv
  simp only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_mul,div_eq_mul_inv]
  ring
end Clock

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Clock.vanishes
#print axioms ClosedSimilarity.Limits.Clock.derivative
