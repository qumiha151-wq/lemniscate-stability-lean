import LengthGrowth.ActualFlow.ReadLift
import LengthGrowth.ActualFlow.ReadContract

/-! A contraction criterion expressed entirely by the source on the moving
interval. The load is obtained by weighted zero extension. Its uniqueness
applies to that extension, which also fixes the imaginary part and exterior. -/

noncomputable section
open MeasureTheory Set Filter
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 850000

namespace readsSource

variable {R ω η : ℝ} {g j : Forcing} {u v : ℝ → ℝ → ℝ}

theorem sub (h : readsSource R ω η g u) (k : readsSource R ω η j v) :
    readsSource R ω η (g-j) (u-v) := by
  filter_upwards [h, k, Lp.coeFn_sub g j] with t ht kt he
  filter_upwards [ht, kt, Lp.coeFn_sub (g t) (j t)] with x hx kx hs
  rw [he, Pi.sub_apply, hs, Pi.sub_apply, hx, kx, Pi.sub_apply, Pi.sub_apply]
  by_cases hp : x ≤ lengthAt R ω t
  · simp only [if_pos hp, mul_sub, Complex.ofReal_sub]
  · simp only [if_neg hp, sub_zero]

theorem unique (h : readsSource R ω η g u) (k : readsSource R ω η j u) : g = j := by
  apply Lp.ext
  filter_upwards [h,k] with t ht kt
  apply Lp.ext
  filter_upwards [ht,kt] with x hx kx
  exact hx.trans kx.symm

theorem readMatches (h : readsSource R ω η g u) : readMatches R ω η g u := by
  filter_upwards [h] with t ht
  have hs : endMeasure (lengthAt R ω t) ≤ half :=
    Measure.restrict_mono (fun _ hx => hx.1) le_rfl
  filter_upwards [ae_mono hs ht, ae_restrict_mem measurableSet_Ioc] with x hx hx'
  rw [hx, if_pos hx'.2, Complex.ofReal_re]

end readsSource

namespace ReadFamily

variable {a : Profile} {R D η K M N J ρ F T : ℝ}
    (S : ReadFamily a R D η K M N J ρ F T)

theorem fixed (ha : Matching.Front a) {r c : ℝ}
    (hr : 0 < r) (hradius : Real.sqrt R * r ≤ readRadius D a.w η K M N J ρ / 2)
    (hc : 0 ≤ c) (hc' : c < 1)
    (hm : ∀ g : Forcing, ‖g‖ ≤ r → ∃ f : ℝ → ℝ → ℝ, Measurable (Function.uncurry f) ∧
      ∀ᵐ t ∂half, S.source g t =ᵐ[endMeasure (lengthAt R a.w t)] f t)
    (hi : ∀ g : Forcing, ‖g‖ ≤ r →
      (∀ᵐ t ∂half, MemLp (S.source g t) 2 (endMeasure (lengthAt R a.w t))) ∧
      Integrable (fun t => (Real.exp (η*t) * endNorm (lengthAt R a.w t) (S.source g t))^2) half)
    (hz : (∫ t, (Real.exp (η*t) * endNorm (lengthAt R a.w t) (S.source 0 t))^2 ∂half) ≤
      ((1-c)*r)^2)
    (hlip : ∀ g j : Forcing, ‖g‖ ≤ r → ‖j‖ ≤ r →
      (∫ t, (Real.exp (η*t) * endNorm (lengthAt R a.w t) (S.source g t - S.source j t))^2 ∂half) ≤
        (c * ‖g-j‖)^2) :
    ∃! g : Forcing, ‖g‖ ≤ r ∧ readsSource R a.w η g (S.source g) ∧
      readBall a R D η K M N J ρ g ∧ readPDE a R (S.u g) (S.q g) (S.source g) ∧
      LengthLaw a R (S.u g) (S.offset g) ∧
      ReadSolution R a.w (S.init.P.pathJet g) (S.q g) ∧
      let k := truncated a R + S.u g 0
      ContDiff ℝ 1 k ∧ k =ᵐ[endMeasure R] S.init.P.initialK g ∧
      (∫ x in (0:ℝ)..R, k x) = (∫ x in (0:ℝ)..R, truncated a R x) ∧
      position R k = 0 ∧ Nonempty (InitialLoop R k) := by
  classical
  have lift : ∀ g : Forcing, ‖g‖ ≤ r → ∃ j : Forcing, readsSource R a.w η j (S.source g) := by
    intro g hg
    obtain ⟨f,hf,he⟩ := hm g hg
    exact source_lift_ae hf he (hi g hg).1 (hi g hg).2
  choose! G hG using lift
  have hzero : ‖G 0‖ ≤ (1-c)*r := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sub_nonneg.mpr hc'.le) hr.le)).mp
    exact (hG 0 (by simpa using hr.le)).norm_sq.trans_le hz
  have hd (g j : Forcing) (hg : ‖g‖ ≤ r) (hj : ‖j‖ ≤ r) :
      ‖G g - G j‖ ≤ c * ‖g-j‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
    exact ((hG g hg).sub (hG j hj)).norm_sq.trans_le (hlip g j hg hj)
  obtain ⟨g,⟨hg,he,hs⟩,hu⟩ := S.contract ha G hr hradius hc hc'
    (fun j hj => (hG j hj).readMatches) hzero hd
  have hg' := hG g hg
  rw [he] at hg'
  exact ⟨g, ⟨hg,hg',hs⟩, fun j hj =>
    hu j ⟨hj.1, (hG j hj.1).unique hj.2.1, hj.2.2⟩⟩

end ReadFamily
end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.readsSource.sub
#print axioms LengthGrowth.RotatingFront.Rows.Join.readsSource.unique
#print axioms LengthGrowth.RotatingFront.Rows.Join.readsSource.readMatches
#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.fixed
