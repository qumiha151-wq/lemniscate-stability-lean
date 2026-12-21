import LengthGrowth.TwoEnds.ArmEnvelope
import LengthGrowth.ActualFlow.ModeTest

/-! # Tests with a weight that depends on both time and space -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}

namespace Weak
variable {f g p q : ℝ → ℝ → ℝ}

variable {φ ψ : ℝ → ℝ}

structure Weight (U V : ℝ → ℝ → ℝ) : Prop where
  value : Continuous (Function.uncurry U)
  time : Continuous (Function.uncurry V)
  smooth : ∀ y : ℝ × ℝ, 0 < y.1 → ContDiffAt ℝ 1 (Function.uncurry U) y
  deriv : ∀ t, 0 < t → ∀ s, HasDerivAt (fun r => U r s) (V t s) t

variable {U V : ℝ → ℝ → ℝ}

theorem Weight.probe (k : Weight U V)
    (hφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ) (sφ : tsupport φ ⊆ Ioi 0)
    (hψ : ContDiff ℝ ∞ ψ) (sψ : tsupport ψ ⊆ Ioo 0 1) :
    ∃ z : Test 1 0, ∀ t : ℝ, 0 < t → ∀ x : ℝ, (z.f (t,x)).re = φ t * ψ x * U t x ∧
      (z.dt t x).re = _root_.deriv φ t * ψ x * U t x + φ t * ψ x * V t x := by
  obtain ⟨B,hB⟩ := kφ.isCompact.bddAbove
  let M := max 1 (B+1)
  let f : ℝ × ℝ → ℂ := fun p => ↑(φ p.1 * ψ p.2 * U p.1 p.2)
  have hc : ContDiff ℝ 1 f := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases ht : y.1 ∈ tsupport φ
    · apply Complex.ofRealCLM.contDiff.contDiffAt.comp y
      exact ((((contDiff_infty.mp hφ 1).comp contDiff_fst).contDiffAt.mul
        ((contDiff_infty.mp hψ 1).comp contDiff_snd).contDiffAt).mul (k.smooth y (sφ ht)))
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    have hs : Tendsto Prod.fst (𝓝 y) (𝓝 y.1) := continuous_fst.continuousAt
    filter_upwards [((notMem_tsupport_iff_eventuallyEq.mp ht).comp_tendsto hs)] with v hv
    change φ v.1 = 0 at hv
    simp [f,hv]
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
  refine ⟨z,fun t ht x => ⟨rfl,?_⟩⟩
  have hd : HasDerivAt (fun r => z.f (r,x))
      (↑(_root_.deriv φ t * ψ x * U t x + φ t * ψ x * V t x) : ℂ) t :=
    ((((hφ.differentiable (by simp) t).hasDerivAt).mul_const (ψ x)).mul
      (k.deriv t ht x)).ofReal_comp
  rw [(z.dt_deriv t x).unique hd,Complex.ofReal_re]

end Weak
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Weak.Weight.probe
