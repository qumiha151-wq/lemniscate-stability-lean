import LengthGrowth.ActualFlow.ReadTest

/-! Separated real tests on the unit interval. The support restriction
in the spatial coordinate suffices for both endpoint conditions. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace LengthGrowth.RotatingFront.Rows.Join

private theorem product_test {φ ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ) (sφ : tsupport φ ⊆ Ioi 0)
    (hψ : ContDiff ℝ ∞ ψ) (sψ : tsupport ψ ⊆ Ioo 0 1) :
    ∃ z : Test 1 0, ∀ t x : ℝ, (z.f (t,x)).re = φ t * ψ x ∧
      (z.dt t x).re = deriv φ t * ψ x := by
  obtain ⟨B,hB⟩ := kφ.isCompact.bddAbove
  let M := max 1 (B+1)
  let f : ℝ × ℝ → ℂ := fun p => ↑(φ p.1 * ψ p.2)
  have hc : ContDiff ℝ 1 f :=
    Complex.ofRealCLM.contDiff.comp
      (((contDiff_infty.mp hφ 1).comp contDiff_fst).mul
        ((contDiff_infty.mp hψ 1).comp contDiff_snd))
  have ho (t x : ℝ) (h : t ≤ 0 ∨ M ≤ t ∨ x ≤ 0 ∨ lengthAt 1 0 t ≤ x) :
      f (t,x) = 0 ∧ fderiv ℝ f (t,x) = 0 := by
    have he : f =ᶠ[𝓝 (t,x)] 0 := by
      by_cases ht : t ∈ tsupport φ
      · have hx : x ∉ tsupport ψ := by
          intro hx
          have h₁ : 0 < t := sφ ht
          have h₂ : t < M := (lt_of_le_of_lt (hB ht) (lt_add_one B)).trans_le (le_max_right _ _)
          have h₃ := sψ hx
          simp only [lengthAt,zero_mul,add_zero] at h
          exact h.elim h₁.not_ge (fun e => e.elim h₂.not_ge (fun e' =>
            e'.elim h₃.1.not_ge h₃.2.not_ge))
        have hs : Tendsto Prod.snd (𝓝 (t,x)) (𝓝 x) := continuous_snd.continuousAt
        filter_upwards [((notMem_tsupport_iff_eventuallyEq.mp hx).comp_tendsto hs)] with p hp
        change ψ p.2 = 0 at hp
        simp [f,hp]
      have hs : Tendsto Prod.fst (𝓝 (t,x)) (𝓝 t) := continuous_fst.continuousAt
      filter_upwards [((notMem_tsupport_iff_eventuallyEq.mp ht).comp_tendsto hs)] with p hp
      change φ p.1 = 0 at hp
      simp [f,hp]
    exact ⟨he.eq_of_nhds,by rw [he.fderiv_eq]; simp⟩
  let z : Test 1 0 := ⟨f,hc,M,le_max_left _ _,ho⟩
  refine ⟨z,fun t x => ⟨rfl,?_⟩⟩
  have hd : HasDerivAt (fun r => z.f (r,x)) (↑(deriv φ t * ψ x) : ℂ) t :=
    (((hφ.differentiable (by simp) t).hasDerivAt).mul_const (ψ x)).ofReal_comp
  rw [(z.dt_deriv t x).unique hd,Complex.ofReal_re]

theorem mode_test {u v : ℝ → ℝ → ℝ} (h : unweighted 1 0 u v) {φ ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ) (sφ : tsupport φ ⊆ Ioi 0)
    (hψ : ContDiff ℝ ∞ ψ) (sψ : tsupport ψ ⊆ Ioo 0 1) :
    (∫ t, (∫ z in Ioc (0:ℝ) 1, ψ z * (deriv φ t * u t z + φ t * v t z)) ∂half) = 0 := by
  obtain ⟨z,hz⟩ := product_test hφ kφ sφ hψ sψ
  have he (t x : ℝ) : (z.dt t x).re * u t x + (z.f (t,x)).re * v t x =
      ψ x * (deriv φ t * u t x + φ t * v t x) := by
    rw [(hz t x).1,(hz t x).2]
    ring
  simpa only [lengthAt,zero_mul,add_zero,he] using (h z).2.2

#print axioms mode_test

end LengthGrowth.RotatingFront.Rows.Join
