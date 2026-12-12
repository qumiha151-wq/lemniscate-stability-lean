import LengthGrowth.ActualFlow.ReadTest
import LengthGrowth.ActualFlow.ReadSmooth
import LengthGrowth.ActualFlow.ReadTop

/-! The real time derivative of the corrected perturbation. Integration on
the moving interval permits separate null sets for each time slice. -/

noncomputable section
open MeasureTheory Set Filter
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 850000

theorem unweighted.add_ae {R ω : ℝ} {u v p q f g : ℝ → ℝ → ℝ}
    (h : unweighted R ω u v) (k : unweighted R ω p q)
    (he : ∀ᵐ t ∂half, ∀ᵐ x ∂endMeasure (lengthAt R ω t),
      f t x = u t x + p t x ∧ g t x = v t x + q t x) :
    unweighted R ω f g := by
  intro z
  let B (a b : ℝ → ℝ → ℝ) (t x : ℝ) :=
    (z.dt t x).re * a t x + (z.f (t,x)).re * b t x
  let I (a b : ℝ → ℝ → ℝ) (t : ℝ) := ∫ x in Ioc 0 (lengthAt R ω t), B a b t x
  obtain ⟨hi,hu,h₀⟩ := h z
  obtain ⟨hj,hp,h₁⟩ := k z
  have hsum : ∀ᵐ t ∂half, IntegrableOn (B f g t) (Ioc 0 (lengthAt R ω t)) ∧
      I f g t = I u v t + I p q t := by
    filter_upwards [hi,hj,he] with t hti htj ht
    have hb : B f g t =ᵐ[endMeasure (lengthAt R ω t)] B u v t + B p q t := by
      filter_upwards [ht] with x hx
      rw [Pi.add_apply]
      unfold B
      rw [hx.1, hx.2]
      ring
    refine ⟨(Integrable.add hti htj).congr hb.symm, ?_⟩
    exact (integral_congr_ae hb).trans (integral_add hti htj)
  have hd : I f g =ᵐ[half] I u v + I p q := hsum.mono fun _ ht => ht.2
  refine ⟨hsum.mono fun _ ht => ht.1, (hu.add hp).congr hd.symm, ?_⟩
  change (∫ t, I f g t ∂half) = 0
  rw [integral_congr_ae hd, integral_add' hu hp, h₀, h₁, add_zero]

theorem Response.read_time {a : Profile} {R η C K ρ M N : ℝ} {k w v : ℝ → ℝ}
    (P : Response a R η C K ρ k w v) (m : Modes R M N a.w η w v)
    (hR : 1 ≤ R) (hw : 0 ≤ a.w) (g : Forcing) :
    unweighted R a.w (P.path g 0) (P.dot g) := by
  have hm : unweighted R a.w (modeJet R a.w C w v (P.z g) 0) (modeTime R a.w C w v (P.z g)) :=
    read_smooth hR hw (m.mode_cont C (P.z g) 0 (by decide))
      (m.time_cont C (P.z g)) (m.time_deriv C (P.z g))
  apply (P.regular g).1.temporal.unweight.add_ae hm
  filter_upwards [P.read_ae g, (P.regular g).2.2] with t ht hu
  have hμ : endMeasure (lengthAt R a.w t) ≤ half :=
    Measure.restrict_mono (show Ioc 0 (lengthAt R a.w t) ⊆ Ioi 0 from fun _ h => h.1) le_rfl
  have h₀ : P.U g t 0 = (P.Y g).1 0 t := hu 0
  filter_upwards [ht.value, ae_mono hμ (P.dot_ae g t)] with x hx hd
  refine ⟨?_,hd⟩
  simp only [path, readLow, if_true, hx, h₀]
  rfl

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.unweighted.add_ae
#print axioms LengthGrowth.RotatingFront.Rows.Join.Response.read_time
