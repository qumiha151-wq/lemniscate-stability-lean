import LengthGrowth.ActualFlow.JoinGap

/-! For a compact perturbation the reference equation has a uniform
two-chart inverse on all sufficiently long intervals. The extension of
the length to negative time is used only to define continuous multipliers. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

def lengthAt (a w t : ℝ) : ℝ := a + w * max t 0

theorem length_cont (a w : ℝ) : Continuous (lengthAt a w) := by
  unfold lengthAt
  fun_prop

theorem length_deriv (a w : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (lengthAt a w) w t := by
  have he : lengthAt a w =ᶠ[𝓝 t] fun s => a + w * s := by
    filter_upwards [lt_mem_nhds ht] with s hs
    rw [lengthAt,max_eq_left hs.le]
  apply HasDerivAt.congr_of_eventuallyEq _ he
  simpa using ((hasDerivAt_id' t).const_mul w).const_add a

structure Patch (L : ℝ → ℝ) (a w : ℝ) where
  R : Reflect L
  d : Cuts L a w
  G : Gap L
  e : LocalError domain L a w (-w)
  f : LocalError evenDomain L a w 0

variable {L : ℝ → ℝ} {a w η : ℝ} {K : D →L[ℂ] H}

def Patch.error (P : Patch L a w) (K : D →L[ℂ] H) : ErrorMap :=
  total P.R K P.G P.e P.f

theorem large_error (K : D →L[ℂ] H) (hk : IsCompactOperator K)
    (w : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℝ, 1 ≤ N ∧ ∀ a : ℝ, N ≤ a → ∀ L : ℝ → ℝ, Continuous L →
      (∀ t, a ≤ L t) → ∃ P : Patch L a w, ‖P.error K‖ ≤ ε := by
  obtain ⟨n,hn,hs⟩ := gap_small K hk (show 0 < ε/2 by linarith)
  let C := cost w (-w) + cost w 0
  refine ⟨max n (C / (ε/2)),hn.trans (le_max_left _ _),fun a ha L hc hl => ?_⟩
  have h₀ : n ≤ a := (le_max_left _ _).trans ha
  have h₁ : 1 ≤ a := hn.trans h₀
  have h₂ (t : ℝ) := h₁.trans (hl t)
  obtain ⟨R⟩ := reflect hc
  obtain ⟨d⟩ := cuts hc h₁ hl w
  obtain ⟨G⟩ := gap_mult hc h₂
  obtain ⟨e⟩ := local_error domain hc h₁ hl w (-w)
  obtain ⟨f⟩ := local_error evenDomain hc h₁ hl w 0
  have hC : C / a ≤ ε/2 := by
    rw [div_le_iff₀ (show 0 < a by linarith),mul_comm]
    exact (div_le_iff₀ (show 0 < ε/2 by linarith)).mp ((le_max_right _ _).trans ha)
  refine ⟨⟨R,d,G,e,f⟩,?_⟩
  change ‖localPair R e f + gapPair K G‖ ≤ ε
  exact (norm_add_le (localPair R e f) (gapPair K G)).trans ((add_le_add ((local_pair_bound R h₁ e f).trans hC)
    (hs (fun t => h₀.trans (hl t)) G)).trans_eq (add_halves ε))

theorem large_inverse (hw : 0 ≤ w) (hk : IsCompactOperator K)
    (c : Chart (farL w + K) η) (r : Chart evenA η) :
    ∃ N : ℝ, 1 ≤ N ∧ ∀ a : ℝ, N ≤ a →
      ∃ (P : Patch (lengthAt a w) a w) (S : Forcing →L[ℝ] Forcing), ‖S‖ ≤ 2 ∧
        ∀ g : Forcing, equation P.R P.d (farL w + K) (P.error K)
          (c.P (first P.d (S g))) (c.Q (first P.d (S g)))
          (r.P (second P.R P.d (S g))) (r.Q (second P.R P.d (S g))) = observe P.R g := by
  have hz := size_pos c r
  obtain ⟨N,hN,h⟩ := large_error K hk w (show 0 < (1/2)/size c r by positivity)
  refine ⟨N,hN,fun a ha => ?_⟩
  have hl (t : ℝ) : a ≤ lengthAt a w t :=
    le_add_of_nonneg_right (mul_nonneg hw (le_max_right _ _))
  obtain ⟨P,hP⟩ := h a ha _ (length_cont a w) hl
  exact ⟨P,correction P.R P.d (fun t => hN.trans (ha.trans (hl t))) c r _
    ((le_div_iff₀ hz).mp hP)⟩

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.large_inverse
