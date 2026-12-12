import LengthGrowth.ActualFlow.ReadJet

/-! The observed equation in unweighted real variables. At a point inside
the interval, the Volterra operator needs only the field to the left of
that point. No assertion about an extension past the moving endpoint is
required. -/

noncomputable section
open MeasureTheory Set Filter
namespace LengthGrowth.RotatingFront.Rows.Join
open Edge Quarter Matching

set_option maxHeartbeats 750000

def jetOp (a : Profile) (L : ℝ) (J : Fin 5 → ℝ → ℝ) (x : ℝ) : ℝ :=
  (applyJet (-a.w) (fun i => (J i x : ℂ)) +
    (core L x : ℂ) * pointDefect a (fun i y => (J i y : ℂ)) x).re

theorem pointDefect_scale (a : Profile) (U : Fin 5 → ℝ → ℂ) (c : ℂ) (x : ℝ) :
    pointDefect a (fun i r => c * U i r) x = c * pointDefect a U x := by
  have hi : (∫ r, (integralKernel a.k (x,r) : ℂ) * (c * U 0 r) ∂half) =
      c * ∫ r, (integralKernel a.k (x,r) : ℂ) * U 0 r ∂half := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun r => mul_left_comm _ c _
  rw [pointDefect, pointDefect, hi]
  ring

theorem form_real (a : Profile) (R t e : ℝ) (J : Fin 5 → ℝ → ℝ) (F : ℝ → ℝ) (x : ℝ) :
    (form a R t (fun i r => ((e * J i r : ℝ) : ℂ)) (fun r => ((e * F r : ℝ) : ℂ)) x).re =
      e * (F x - jetOp a (lengthAt R a.w t) J x) := by
  have eq : form a R t (fun i r => ((e * J i r : ℝ) : ℂ)) (fun r => ((e * F r : ℝ) : ℂ)) x =
      (e : ℂ) * ((F x : ℂ) - (applyJet (-a.w) (fun i => (J i x : ℂ)) +
        (core (lengthAt R a.w t) x : ℂ) * pointDefect a (fun i y => (J i y : ℂ)) x)) := by
    simp only [form, Complex.ofReal_mul]
    rw [pointDefect_scale a (fun i y => (J i y : ℂ))]
    unfold applyJet
    ring
  rw [eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.sub_re, Complex.ofReal_re]
  rfl

private theorem form_on_segment (a : Profile) (R t : ℝ) {U W : Fin 5 → ℝ → ℂ} {V Z : ℝ → ℂ}
    (he : ∀ᵐ x ∂endMeasure (lengthAt R a.w t), (∀ i, U i x = W i x) ∧ V x = Z x) :
    ∀ᵐ x ∂endMeasure (lengthAt R a.w t), form a R t U V x = form a R t W Z x := by
  have hh := ae_imp_of_ae_restrict (μ := volume) (s := Ioc 0 (lengthAt R a.w t)) he
  filter_upwards [he, ae_restrict_mem measurableSet_Ioc] with x hx hm
  have hr : ∀ᵐ r ∂half, r < x → U 0 r = W 0 r := by
    filter_upwards [half_pos, ae_restrict_of_ae hh] with r hp hs
    exact fun hl => (hs ⟨hp, hl.le.trans hm.2⟩).1 0
  rw [form, form, hx.2, pointDefect_congr a hx.1 hr, funext hx.1]

theorem Response.real_equation {a : Profile} {R η C K ρ : ℝ} {k w v : ℝ → ℝ}
    (P : Response a R η C K ρ k w v) (g : Forcing) :
    ∀ᵐ t ∂half, ∀ᵐ x ∂endMeasure (lengthAt R a.w t),
      Real.exp (η*t) * (P.dot g t x - jetOp a (lengthAt R a.w t) (P.pathJet g t) x) =
        (g t x).re := by
  filter_upwards [P.shift_ae g, P.equation g] with t hs he
  have sub : endMeasure (lengthAt R a.w t) ≤ half := Measure.restrict_mono (fun _ hx => hx.1) le_rfl
  have hm : ∀ᵐ x ∂endMeasure (lengthAt R a.w t), x < lengthAt R a.w t := by
    rw [endMeasure, ← restrict_Ioo_eq_restrict_Ioc]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun _ hx => hx.2
  have hf := form_on_segment a R t
    (W := fun i r => ((Real.exp (η*t) * P.pathJet g t i r : ℝ) : ℂ))
    (Z := fun r => ((Real.exp (η*t) * P.dot g t r : ℝ) : ℂ)) hs
  filter_upwards [ae_mono sub he, hf, hm] with x hx hfx hmx
  rw [← form_real a R t (Real.exp (η*t)) (P.pathJet g t) (P.dot g t) x, ← hfx]
  exact hx hmx

#print axioms pointDefect_scale
#print axioms form_real
#print axioms Response.real_equation

end LengthGrowth.RotatingFront.Rows.Join
