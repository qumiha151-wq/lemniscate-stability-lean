import LengthGrowth.ActualFlow.ReadSource
import LengthGrowth.ActualFlow.ScaleIntegral

/-! The unweighted weak time derivative is square integrable on each
finite time window, including up to the initial trace. -/

noncomputable section
open MeasureTheory Filter Set
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 800000

private theorem dot_mode_cont {L : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    (hL : Continuous L) (hv : Continuous (Function.uncurry v)) :
    Continuous (fun t => (endNorm (L t) (v t))^2) := by
  have h₂ : Continuous (Function.uncurry (fun t x => (v t x)^2)) := by
    change Continuous (fun z : ℝ × ℝ => (Function.uncurry v z)^2)
    fun_prop
  have h : Continuous (fun t => ∫ x in (0:ℝ)..max (L t) 0, (v t x)^2) :=
    (moving_integral (f := fun t x => (v t x)^2) h₂).comp
      (continuous_id'.prodMk (hL.max continuous_const))
  apply h.congr
  intro t
  rw [endNorm,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  rcases le_total 0 (L t) with ht|ht
  · rw [max_eq_left ht,intervalIntegral.integral_of_le ht]
  rw [max_eq_right ht,Ioc_eq_empty_of_le ht]
  simp

private theorem dot_size {f v : ℝ → ℝ} {L c : ℝ} (F : H)
    (hc : 0 ≤ c) (hv : Continuous v)
    (he : ∀ᵐ x ∂half, f x = c * (F x).re + v x) :
    endNorm L f ≤ c * ‖F‖ + endNorm L v := by
  have hs : endMeasure L ≤ half :=
    Measure.restrict_mono (show Ioc 0 L ⊆ Ioi 0 from fun _ h => h.1) le_rfl
  let u (x : ℝ) := (F x).re
  let w (x : ℝ) := c*u x
  have hm : MemLp w 2 (endMeasure L) :=
    (read_memLp (L := L) F (u := u) (Eventually.of_forall fun _ => rfl)).const_mul c
  have hn := read_mem hv L
  have heq : endNorm L f = endNorm L (w+v) := by
    unfold endNorm
    apply congrArg Real.sqrt
    apply integral_congr_ae
    filter_upwards [ae_mono hs he] with x hx
    exact congrArg (fun r : ℝ => r^2) hx
  have ha : endNorm L (w+v) ≤ endNorm L w + endNorm L v := by
    rw [endNorm_lp (hm.add hn), MemLp.toLp_add, endNorm_lp hm, endNorm_lp hn]
    exact norm_add_le _ _
  have hb : endNorm L u ≤ ‖F‖ := read_norm F (Eventually.of_forall fun _ => rfl)
  rw [heq]
  refine ha.trans (add_le_add ?_ le_rfl)
  exact (read_scale (L := L) (f := u) c hc).le.trans (mul_le_mul_of_nonneg_left hb hc)

theorem dot_local_integrable {L : ℝ → ℝ} {f v : ℝ → ℝ → ℝ} {η : ℝ}
    (F : Forcing) (hL : Continuous L) (hf : Measurable (Function.uncurry f))
    (hv : Continuous (Function.uncurry v))
    (he : ∀ t, ∀ᵐ x ∂half, f t x = Real.exp (-η*t) * (F t x).re + v t x)
    (T : ℝ) (hT : 0 < T) :
    IntegrableOn (fun t => (endNorm (L t) (f t))^2) (Ioc (0:ℝ) T) := by
  let A := Real.exp (|η| * T)
  have hi : Integrable (fun t => ‖F t‖^2) half :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp F).1).mp (Lp.memLp F)
  have hμ : endMeasure T ≤ half :=
    Measure.restrict_mono (show Ioc 0 T ⊆ Ioi 0 from fun _ h => h.1) le_rfl
  have hv₂ : Integrable (fun t => (endNorm (L t) (v t))^2) (endMeasure T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
      ((dot_mode_cont hL hv).intervalIntegrable 0 T)
  have hm : Integrable (fun t => 2 * (A^2 * ‖F t‖^2 + (endNorm (L t) (v t))^2))
      (endMeasure T) := (((hi.mono_measure hμ).const_mul _).add hv₂).const_mul _
  apply hm.mono' ((endNorm_meas hL.measurable hf).pow_const 2).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ha : Real.exp (-η*t) ≤ A := Real.exp_le_exp.mpr
    (mul_le_mul (neg_le_abs η) ht.2 ht.1.le (abs_nonneg _))
  have hb := (dot_size (L := L t) (F t) (Real.exp_pos _).le
    (hv.uncurry_left t) (he t)).trans (add_le_add (mul_le_mul_of_nonneg_right ha
      (norm_nonneg _)) le_rfl)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ (endNorm_nonneg _ _) hb 2).trans ?_
  linarith only [sq_nonneg (A * ‖F t‖ - endNorm (L t) (v t))]

variable {a : Profile} {R η C K ρ M N D J F T₀ : ℝ} {k w v : ℝ → ℝ}

theorem Response.dot_local (P : Response a R η C K ρ k w v) (m : Modes R M N a.w η w v)
    (g : Forcing) (T : ℝ) (hT : 0 < T) :
    IntegrableOn (fun t => (endNorm (lengthAt R a.w t) (P.dot g t))^2) (Ioc (0:ℝ) T) :=
  dot_local_integrable (P.Y g).2 (length_cont R a.w) (P.dot_meas m g)
    (m.time_cont C (P.z g)) (P.dot_ae g) T hT

theorem ReadFamily.dot_local (S : ReadFamily a R D η K M N J ρ F T₀) (g : Forcing)
    (T : ℝ) (hT : 0 < T) :
    IntegrableOn (fun t => (endNorm (lengthAt R a.w t) (S.q g t))^2) (Ioc (0:ℝ) T) :=
  S.init.P.dot_local S.init.modes g T hT

#print axioms dot_local_integrable
#print axioms Response.dot_local
#print axioms ReadFamily.dot_local

end LengthGrowth.RotatingFront.Rows.Join
