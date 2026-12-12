import LengthGrowth.ActualFlow.ReadReal

/-! Identification of the real jet operator. Its value at x depends on
the jet at x and the zeroth component on the interval from 0 to x.
On reconstructed slices the four successive spatial derivatives
have the expected meaning almost everywhere. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
open Edge Corrector

set_option maxHeartbeats 850000

theorem jetOp_reference {a : Profile} (h : Matching.Front a) (L : ℝ) (v : ℝ → ℝ)
    {x : ℝ} (hx : 0 ≤ x) :
    jetOp a L (fun i => iteratedDeriv i.val v) x = referenceOp a L v x := by
  change (applyJet (-a.w) (fun i => embeddedJet v i x) +
    (core L x : ℂ) * pointDefect a (embeddedJet v) x).re = _
  rw [embedded_far, embedded_defect h v hx, referenceOp]
  norm_cast

theorem jetOp_congr (a : Profile) (L : ℝ) {J W : Fin 5 → ℝ → ℝ} {x : ℝ}
    (hx : ∀ i, J i x = W i x) (he : ∀ᵐ y ∂endMeasure x, J 0 y = W 0 y) :
    jetOp a L J x = jetOp a L W x := by
  have hp (i : Fin 5) : (J i x : ℂ) = (W i x : ℂ) := congrArg Complex.ofReal (hx i)
  have hr : ∀ᵐ r ∂half, r < x → (J 0 r : ℂ) = (W 0 r : ℂ) := by
    have hh := ae_imp_of_ae_restrict (μ := volume) (s := Ioc 0 x) he
    filter_upwards [half_pos, ae_restrict_of_ae hh] with r hp hs
    exact fun hl => congrArg Complex.ofReal (hs ⟨hp, hl.le⟩)
  have hd := pointDefect_congr a (U := fun i r => (J i r : ℂ))
    (W := fun i r => (W i r : ℂ)) hp hr
  rw [jetOp, jetOp, hd, funext hp]

theorem jetOp_identify {a : Profile} (h : Matching.Front a) (L : ℝ) (v : ℝ → ℝ)
    {J : Fin 5 → ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hj : ∀ i, J i x = iteratedDeriv i.val v x) (he : ∀ᵐ y ∂endMeasure x, J 0 y = v y) :
    jetOp a L J x = referenceOp a L v x := by
  rw [← jetOp_reference h L v hx]
  exact jetOp_congr a L hj (by simpa only [Fin.val_zero, iteratedDeriv_zero] using he)

theorem jetOp_identify_ae {a : Profile} (h : Matching.Front a) (L : ℝ) (v : ℝ → ℝ)
    {J : Fin 5 → ℝ → ℝ}
    (hj : ∀ᵐ x ∂endMeasure L, ∀ i, J i x = iteratedDeriv i.val v x) :
    ∀ᵐ x ∂endMeasure L, jetOp a L J x = referenceOp a L v x := by
  filter_upwards [hj, ae_restrict_mem measurableSet_Ioc] with x hx hm
  apply jetOp_identify h L v hm.1.le hx
  have hs : endMeasure x ≤ endMeasure L := Measure.restrict_mono (Ioc_subset_Ioc_right hm.2) le_rfl
  filter_upwards [ae_mono hs hj] with y hy
  simpa only [Fin.val_zero, iteratedDeriv_zero] using hy 0

namespace Response

variable {a : Profile} {R η C K ρ M N : ℝ} {k w v : ℝ → ℝ}
  (P : Response a R η C K ρ k w v)

theorem pathJet_identify (m : Modes R M N a.w η w v) (hR : 1 ≤ R) (hw : 0 ≤ a.w)
    (g : Forcing) :
    ∀ᵐ t ∂half, ∀ᵐ x ∂endMeasure (lengthAt R a.w t), ∀ i : Fin 5,
      P.pathJet g t i x = iteratedDeriv i.val (P.path g 0 t) x := by
  filter_upwards [P.path_second m g] with t h₂
  let I := Ioo (0:ℝ) (lengthAt R a.w t)
  have ho : IsOpen I := isOpen_Ioo
  have j₁ : iteratedDeriv 1 (P.path g 0 t) = P.path g 1 t := by
    rw [iteratedDeriv_one]
    exact funext fun x => (P.path_deriv m g t x).deriv
  have j₂ : EqOn (iteratedDeriv 2 (P.path g 0 t)) (P.upper g 0 t) I := by
    change EqOn (iteratedDeriv (1+1) (P.path g 0 t)) (P.upper g 0 t) I
    rw [iteratedDeriv_succ, j₁]
    exact fun x hx => (h₂ x hx).deriv
  have j₃ : EqOn (iteratedDeriv 3 (P.path g 0 t)) (P.upper g 1 t) I := by
    intro x hx
    have hn : iteratedDeriv 2 (P.path g 0 t) =ᶠ[𝓝 x] P.upper g 0 t :=
      by filter_upwards [ho.mem_nhds hx] with y hy using j₂ hy
    rw [show (3:ℕ) = 2+1 from rfl, iteratedDeriv_succ, hn.deriv_eq]
    exact (P.upper_deriv m g t x).deriv
  have hi : ∀ᵐ x ∂endMeasure (lengthAt R a.w t), x ∈ I := by
    rw [endMeasure, ← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hi, P.fourth_deriv m hR hw g t] with x hx h₄
  have j₄ : iteratedDeriv 4 (P.path g 0 t) x = P.fourth g t x := by
    have hn : iteratedDeriv 3 (P.path g 0 t) =ᶠ[𝓝 x] P.upper g 1 t :=
      by filter_upwards [ho.mem_nhds hx] with y hy using j₃ hy
    rw [show (4:ℕ) = 3+1 from rfl, iteratedDeriv_succ, hn.deriv_eq]
    exact h₄.deriv
  intro i
  fin_cases i
  · change P.path g 0 t x = iteratedDeriv 0 (P.path g 0 t) x
    rw [iteratedDeriv_zero]
  · exact (congrFun j₁ x).symm
  · exact (j₂ hx).symm
  · exact (j₃ hx).symm
  · exact j₄.symm

theorem reference_equation (m : Modes R M N a.w η w v) (h : Matching.Front a)
    (hR : 1 ≤ R) (hw : 0 ≤ a.w) (g : Forcing) :
    ∀ᵐ t ∂half, ∀ᵐ x ∂endMeasure (lengthAt R a.w t),
      Real.exp (η*t) * (P.dot g t x - referenceOp a (lengthAt R a.w t) (P.path g 0 t) x) =
        (g t x).re := by
  filter_upwards [P.real_equation g, P.pathJet_identify m hR hw g] with t he hj
  filter_upwards [he, jetOp_identify_ae h _ (P.path g 0 t) hj] with x hx hi
  rwa [← hi]

end Response

#print axioms jetOp_reference
#print axioms jetOp_congr
#print axioms jetOp_identify
#print axioms jetOp_identify_ae
#print axioms Response.pathJet_identify
#print axioms Response.reference_equation

end LengthGrowth.RotatingFront.Rows.Join
