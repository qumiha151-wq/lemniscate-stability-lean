import LengthGrowth.ActualFlow.ReadFixed

/-! A sufficient condition for the source contraction in terms of integrable
majorants. Joint measurability is required only of representatives. The
budget at zero and the difference budgets control every individual input. -/

noncomputable section
open MeasureTheory Set Filter
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 850000

def sourceBudget (R w η : ℝ) (f : ℝ → ℝ → ℝ) (B : ℝ) : Prop :=
  ∃ h : ℝ → ℝ, Integrable h half ∧ (∫ t, h t ∂half) ≤ B^2 ∧
    ∀ᵐ t ∂half, (Real.exp (η*t)*endNorm (lengthAt R w t) (f t))^2 ≤ h t

namespace sourceBudget

variable {R w η A B : ℝ} {f g : ℝ → ℝ → ℝ}

theorem integral (h : sourceBudget R w η f B)
    (hm : ∃ F : ℝ → ℝ → ℝ, Measurable (Function.uncurry F) ∧
      ∀ᵐ t ∂half, f t =ᵐ[endMeasure (lengthAt R w t)] F t) :
    Integrable (fun t => (Real.exp (η*t) * endNorm (lengthAt R w t) (f t))^2) half ∧
    (∫ t, (Real.exp (η*t) * endNorm (lengthAt R w t) (f t))^2 ∂half) ≤ B^2 := by
  obtain ⟨H,hi,hb,he⟩ := h
  obtain ⟨F,hF,hf⟩ := hm
  have hn : AEStronglyMeasurable (fun t => endNorm (lengthAt R w t) (f t)) half := by
    apply (endNorm_meas (length_cont R w).measurable hF).aestronglyMeasurable.congr
    filter_upwards [hf] with t ht
    unfold endNorm
    apply congrArg Real.sqrt
    exact integral_congr_ae (ht.mono fun _ hx => congrArg (fun y : ℝ => y^2) hx.symm)
  have hx : Continuous (fun t : ℝ => Real.exp (η*t)) := by fun_prop
  have hu : Integrable (fun t => (Real.exp (η*t) * endNorm (lengthAt R w t) (f t))^2) half := by
    apply hi.mono' ((hx.aestronglyMeasurable.mul hn).pow 2)
    filter_upwards [he] with t ht
    change ‖(Real.exp (η*t) * endNorm (lengthAt R w t) (f t))^2‖ ≤ H t
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  exact ⟨hu, (integral_mono_ae hu hi he).trans hb⟩

theorem sub (h : sourceBudget R w η f A) (k : sourceBudget R w η g B)
    (hf : ∀ᵐ t ∂half, MemLp (f t) 2 (endMeasure (lengthAt R w t)))
    (hg : ∀ᵐ t ∂half, MemLp (g t) 2 (endMeasure (lengthAt R w t))) :
    sourceBudget R w η (f-g) (Real.sqrt (2*(A^2+B^2))) := by
  obtain ⟨H,hi,hb,he⟩ := h
  obtain ⟨K,hj,hc,hk⟩ := k
  refine ⟨fun t => 2*(H t+K t), (hi.add hj).const_mul _, ?_, ?_⟩
  · rw [integral_const_mul, integral_add hi hj, Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_left (add_le_add hb hc) (by norm_num)
  filter_upwards [hf,hg,he,hk] with t hu hv hs ht
  have hh := mul_le_mul_of_nonneg_left (endNorm_sub hu hv) (Real.exp_pos (η*t)).le
  rw [mul_add] at hh
  rw [Pi.sub_apply]
  refine (pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (endNorm_nonneg _ _)) hh 2).trans ?_
  linarith only [hs, ht, sq_nonneg (Real.exp (η*t)*endNorm (lengthAt R w t) (f t) -
    Real.exp (η*t)*endNorm (lengthAt R w t) (g t))]

theorem mono (h : sourceBudget R w η f A) (ha : 0 ≤ A) (hab : A ≤ B) :
    sourceBudget R w η f B := by
  obtain ⟨H,hi,hb,he⟩ := h
  exact ⟨H, hi, hb.trans (pow_le_pow_left₀ ha hab 2), he⟩

private theorem sub_rep
    (hf : ∃ F : ℝ → ℝ → ℝ, Measurable (Function.uncurry F) ∧
      ∀ᵐ t ∂half, f t =ᵐ[endMeasure (lengthAt R w t)] F t)
    (hg : ∃ G : ℝ → ℝ → ℝ, Measurable (Function.uncurry G) ∧
      ∀ᵐ t ∂half, g t =ᵐ[endMeasure (lengthAt R w t)] G t) :
    ∃ H : ℝ → ℝ → ℝ, Measurable (Function.uncurry H) ∧
      ∀ᵐ t ∂half, (f-g) t =ᵐ[endMeasure (lengthAt R w t)] H t := by
  obtain ⟨F,hF,he⟩ := hf
  obtain ⟨G,hG,hj⟩ := hg
  refine ⟨F-G, ?_, ?_⟩
  · rw [show Function.uncurry (F-G) = Function.uncurry F - Function.uncurry G by
      funext s; cases s; rfl]
    exact hF.sub hG
  filter_upwards [he,hj] with t ht hk
  exact ht.sub hk

end sourceBudget

namespace ReadFamily

variable {a : Profile} {R D η K M N J ρ F T : ℝ}
    (S : ReadFamily a R D η K M N J ρ F T)

def solves (r : ℝ) (g : Forcing) : Prop :=
  ‖g‖ ≤ r ∧ readsSource R a.w η g (S.source g) ∧
  readBall a R D η K M N J ρ g ∧ readPDE a R (S.u g) (S.q g) (S.source g) ∧
  LengthLaw a R (S.u g) (S.offset g) ∧
  ReadSolution R a.w (S.init.P.pathJet g) (S.q g) ∧
  let k := truncated a R + S.u g 0
  ContDiff ℝ 1 k ∧ k =ᵐ[endMeasure R] S.init.P.initialK g ∧
  (∫ x in (0:ℝ)..R, k x) = (∫ x in (0:ℝ)..R, truncated a R x) ∧
  position R k = 0 ∧ Nonempty (InitialLoop R k)

theorem fixed_budget (ha : Matching.Front a) {r c : ℝ}
    (hr : 0 < r) (hradius : Real.sqrt R * r ≤ readRadius D a.w η K M N J ρ / 2)
    (hc : 0 ≤ c) (hc' : c < 1)
    (hm : ∀ g : Forcing, readBall a R D η K M N J ρ g →
      ∃ f : ℝ → ℝ → ℝ, Measurable (Function.uncurry f) ∧
        ∀ᵐ t ∂half, S.source g t =ᵐ[endMeasure (lengthAt R a.w t)] f t)
    (hmem : ∀ g : Forcing, readBall a R D η K M N J ρ g →
      ∀ᵐ t ∂half, MemLp (S.source g t) 2 (endMeasure (lengthAt R a.w t)))
    (hz : sourceBudget R a.w η (S.source 0) ((1-c)*r))
    (hlip : ∀ g j : Forcing, ‖g‖ ≤ r → ‖j‖ ≤ r →
      sourceBudget R a.w η (S.source g - S.source j) (c*‖g-j‖)) :
    ∃! g : Forcing, S.solves r g := by
  have hb {g : Forcing} (hg : ‖g‖ ≤ r) : readBall a R D η K M N J ρ g :=
    (mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg _)).trans hradius
  have h₀ : ‖(0:Forcing)‖ ≤ r := by simpa using hr.le
  refine S.fixed ha hr hradius hc hc' (fun g hg => hm g (hb hg)) ?_
    (hz.integral (hm 0 (hb h₀))).2 ?_
  · intro g hg
    have hm₀ := hmem 0 (hb h₀)
    have hmg := hmem g (hb hg)
    have hsub : ∀ᵐ t ∂half, MemLp ((S.source 0 - S.source g) t) 2
        (endMeasure (lengthAt R a.w t)) := by
      filter_upwards [hm₀,hmg] with t ht hu
      exact ht.sub hu
    have hu := hz.sub (hlip 0 g h₀ hg) hm₀ hsub
    rw [sub_sub_cancel] at hu
    exact ⟨hmg, (hu.integral (hm g (hb hg))).1⟩
  · intro g j hg hj
    exact ((hlip g j hg hj).integral
      (sourceBudget.sub_rep (hm g (hb hg)) (hm j (hb hj)))).2

end ReadFamily
end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.sourceBudget.integral
#print axioms LengthGrowth.RotatingFront.Rows.Join.sourceBudget.sub
#print axioms LengthGrowth.RotatingFront.Rows.Join.sourceBudget.mono
#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.fixed_budget
