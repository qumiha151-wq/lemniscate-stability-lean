import LengthGrowth.ActualFlow.PureCurve

/-! The arclength derivatives and total length are invariant under a
smooth increasing change of labels with one turn per period. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a T : ℝ} {n : ℕ} {i j k m : Bool} {f g : ℝ → ℝ → ℝ}

variable {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ} {R ω₀ : ℝ} {l : ℝ → ℝ}

variable {t z : ℝ}
open scoped ContDiff

variable {X Y θ K A Z : ℝ → ℝ → ℝ} {v : ℝ → ℝ}

theorem NormalLoop.to_pure (h : NormalLoop X Y θ K A v) (hz : Labels Z)
    (hv : ∀ t, 0 ≤ t → ∀ u,
      HasDerivAt (fun r => X r (Z r u))
        (elasticTerm (v t) (K t) (Z t u) * Real.sin (θ t (Z t u))) t ∧
      HasDerivAt (fun r => Y r (Z r u))
        (-elasticTerm (v t) (K t) (Z t u) * Real.cos (θ t (Z t u))) t) :
    FreeLoop (relabel X Z) (relabel Y Z) (relabel θ Z) (relabel K Z)
      (relFirst v K Z) (relSecond v K Z) (relSpeed v Z) := by
  constructor
  · intro t ht
    exact ⟨hz.wrap ht (h.closed t ht).1,hz.wrap ht (h.closed t ht).2⟩
  · exact fun t ht => hz.wrap ht (h.angle t ht)
  · intro t ht
    obtain ⟨hx,hy,ha,hk⟩ := h.smooth t ht
    have hs := hz.smooth t ht
    exact ⟨hx.comp hs,hy.comp hs,ha.comp hs,hk.comp hs⟩
  · exact fun t ht u => mul_pos (h.pos t ht) (hz.pos t ht u)
  · intro t ht u
    obtain ⟨hx,hy⟩ := h.tangent t ht (Z t u)
    constructor
    · apply (hx.comp u (hz.derivative ht u)).congr_deriv
      unfold relSpeed relabel
      ring
    · apply (hy.comp u (hz.derivative ht u)).congr_deriv
      unfold relSpeed relabel
      ring
  · intro t ht u
    apply ((h.curvature t ht (Z t u)).comp u (hz.derivative ht u)).congr_deriv
    unfold relSpeed relabel
    ring
  · intro t ht u
    have hk := ((h.smooth t ht).2.2.2.differentiable (by simp) (Z t u)).hasDerivAt
    apply (hk.comp u (hz.derivative ht u)).congr_deriv
    unfold relSpeed relFirst
    have hp := h.pos t ht
    field_simp
  · intro t ht u
    have h₂ := (contDiff_infty_iff_deriv.mp (h.smooth t ht).2.2.2).2
    have hd := (h₂.differentiable (by simp) (Z t u)).hasDerivAt
    apply ((hd.comp u (hz.derivative ht u)).const_mul ((v t)⁻¹)).congr_deriv
    unfold relSpeed relSecond
    rw [iteratedDeriv_succ,iteratedDeriv_one]
    have hp := h.pos t ht
    field_simp
  · exact hv


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.NormalLoop.to_pure
