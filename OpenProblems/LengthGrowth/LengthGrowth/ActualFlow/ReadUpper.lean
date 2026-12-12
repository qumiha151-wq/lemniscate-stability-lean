import LengthGrowth.ActualFlow.ReadLow
import LengthGrowth.ActualFlow.ReadHigh

/-! The two upper reconstructed jets. The fourth L² field need only be
strongly measurable in time. Its two successive primitives are continuous
in space and jointly measurable in space and time. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
open Edge Corrector

set_option maxHeartbeats 750000

theorem readLow_parameters (i : Fin 2) :
    Continuous (fun p : (ℝ × H) × ℝ =>
      readLow p.1.1 (fun _ => p.1.2) i p.2) := by
  have hl : Continuous (fun p : (ℝ × H) × ℝ => p.1.1) := continuous_fst.fst
  have hu : Continuous (fun p : (ℝ × H) × ℝ => p.1.2) := continuous_fst.snd
  have hs : Continuous (Function.uncurry (fun p : ℝ × H => readSlope p.1 p.2)) :=
    (read_cont.comp (hu.prodMk (continuous_snd.min hl))).sub (read_cont.comp (hu.prodMk hl))
  by_cases hi : i = 0
  · simp only [readLow, hi, if_true]
    exact intervalIntegral.continuous_parametric_primitive_of_continuous hs
  · simp only [readLow, hi, if_false]
    exact hs

variable {a : Profile} {R η C K ρ M N : ℝ} {k w v : ℝ → ℝ}

namespace Response

variable (P : Response a R η C K ρ k w v)

def upper (g : Forcing) (i : Fin 2) (t x : ℝ) :=
  Real.exp (-η*t) * readLow (lengthAt R a.w t) (fun _ => (P.Y g).1 4 t) i x +
    modeJet R a.w C w v (P.z g) (i.val+2) t x

theorem upper_cont (m : Modes R M N a.w η w v) (g : Forcing) (i : Fin 2) (t : ℝ) :
    Continuous (P.upper g i t) :=
  (continuous_const.mul (readLow_cont _ _ i)).add
    ((m.mode_cont C (P.z g) (i.val+2) (by omega)).uncurry_left t)

theorem upper_meas (m : Modes R M N a.w η w v) (g : Forcing) (i : Fin 2) :
    Measurable (Function.uncurry (P.upper g i)) := by
  have hf : StronglyMeasurable (fun p : ℝ × ℝ => (P.Y g).1 4 p.1) :=
    (Lp.stronglyMeasurable ((P.Y g).1 4)).comp_measurable measurable_fst
  have hl : StronglyMeasurable (fun p : ℝ × ℝ => lengthAt R a.w p.1) :=
    ((length_cont R a.w).comp continuous_fst).stronglyMeasurable
  have hu := (readLow_parameters i).comp_stronglyMeasurable
    ((hl.prodMk hf).prodMk measurable_snd.stronglyMeasurable)
  have he : Continuous (fun p : ℝ × ℝ => Real.exp (-η*p.1)) := by fun_prop
  exact (he.measurable.mul hu.measurable).add
    (m.mode_cont C (P.z g) (i.val+2) (by omega)).measurable

theorem upper_deriv (m : Modes R M N a.w η w v) (g : Forcing) (t x : ℝ) :
    HasDerivAt (P.upper g 0 t) (P.upper g 1 t x) x :=
  ((readValue_deriv (lengthAt R a.w t) ((P.Y g).1 4 t) x).const_mul (Real.exp (-η*t))).add
    (m.mode_deriv C (P.z g) 2 (by decide) t x)

theorem path_second (m : Modes R M N a.w η w v) (g : Forcing) :
    ∀ᵐ t ∂half, ∀ x ∈ Ioo 0 (lengthAt R a.w t),
      HasDerivAt (P.path g 1 t) (P.upper g 0 t x) x := by
  filter_upwards [(P.regular g).1.spatial.read (P.regular g).2.2] with t ht
  intro x hx
  have hu := readSlope_deriv (readValue_cont _ _) ht.2.1 hx
  exact (hu.const_mul (Real.exp (-η*t))).add (m.mode_deriv C (P.z g) 1 (by decide) t x)

theorem upper_ends (m : Modes R M N a.w η w v) (hR : 1 ≤ R) (hw : 0 ≤ a.w)
    (g : Forcing) {t : ℝ} (ht : 0 ≤ t) :
    P.upper g 0 t 0 = 0 ∧ P.upper g 1 t (lengthAt R a.w t) = 0 := by
  change Real.exp _ * readValue _ _ 0 + modeJet _ _ _ _ _ _ 2 t 0 = 0 ∧
    Real.exp _ * readSlope _ _ _ + modeJet _ _ _ _ _ _ 3 t _ = 0
  rw [readValue_left, readSlope_right, m.mode_left C (P.z g) hR 2 (mul_nonneg hw ht)]
  have hz : modeJet R a.w C w v (P.z g) 3 t (lengthAt R a.w t) = 0 := by
    rw [lengthAt, max_eq_left ht, modeJet, fastSpace, spaceTerm,
      m.fast.endpoints t ht _ (.inr le_rfl) 3,
      quiet hR m.normalized.outside hw t ht _ (.inr le_rfl) 3]
    ring
  simp [hz]

#print axioms upper_cont
#print axioms upper_meas
#print axioms upper_deriv
#print axioms path_second
#print axioms upper_ends

end Response
end LengthGrowth.RotatingFront.Rows.Join
