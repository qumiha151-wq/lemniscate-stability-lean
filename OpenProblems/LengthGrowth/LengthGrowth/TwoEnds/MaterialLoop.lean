import LengthGrowth.TwoEnds.CarriedArc
import LengthGrowth.ActualFlow.PureSpace

/-! # A purely normal parametrization with integer monodromy and its length identity -/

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

namespace Neumann


variable {j : ℤ}

variable {X Y θ K A Z : ℝ → ℝ → ℝ} {v : ℝ → ℝ}

structure Material (j : ℤ) (X Y θ K P S V : ℝ → ℝ → ℝ) : Prop where
  closed : ∀ t, 0 ≤ t → Function.Periodic (X t) 4 ∧ Function.Periodic (Y t) 4
  turn : ∀ t, 0 ≤ t → ∀ z, θ t (z+4) = θ t z + j*(2*Real.pi)
  smooth : ∀ t, 0 ≤ t → ContDiff ℝ ∞ (X t) ∧ ContDiff ℝ ∞ (Y t) ∧
    ContDiff ℝ ∞ (θ t) ∧ ContDiff ℝ ∞ (K t)
  immersed : ∀ t, 0 ≤ t → ∀ u, 0 < V t u
  tangent : ∀ t, 0 ≤ t → ∀ u,
    HasDerivAt (X t) (V t u * Real.cos (θ t u)) u ∧
    HasDerivAt (Y t) (V t u * Real.sin (θ t u)) u
  curvature : ∀ t, 0 ≤ t → ∀ u, HasDerivAt (θ t) (V t u * K t u) u
  first : ∀ t, 0 ≤ t → ∀ u, HasDerivAt (K t) (V t u * P t u) u
  second : ∀ t, 0 ≤ t → ∀ u, HasDerivAt (P t) (V t u * S t u) u
  velocity : ∀ t, 0 ≤ t → ∀ u,
    HasDerivAt (fun r => X r u) ((S t u + (K t u)^3/2) * Real.sin (θ t u)) t ∧
    HasDerivAt (fun r => Y r u) (-(S t u + (K t u)^3/2) * Real.cos (θ t u)) t

theorem Material.speed {P S V : ℝ → ℝ → ℝ} (h : Material j X Y θ K P S V)
    (ht : 0 ≤ t) (u : ℝ) :
    Real.sqrt ((deriv (X t) u)^2 + (deriv (Y t) u)^2) = V t u := by
  obtain ⟨hx,hy⟩ := h.tangent t ht u
  rw [hx.deriv,hy.deriv,mul_pow,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one,
    Real.sqrt_sq (h.immersed t ht u).le]

theorem material_length {P S : ℝ → ℝ → ℝ} (h : Labels Z)
    (hf : Material j X Y θ K P S (relSpeed v Z)) (ht : 0 ≤ t) :
    planeLength (X t) (Y t) = 4 * v t := by
  unfold planeLength
  simp_rw [hf.speed ht,relSpeed]
  have hc : Continuous (deriv (Z t)) := (contDiff_infty_iff_deriv.mp (h.smooth t ht)).2.continuous
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => h.derivative ht u)
      (hc.intervalIntegrable 0 4)]
  have he := h.shift t ht 0
  rw [zero_add] at he
  rw [he]
  ring


theorem DrivenLoop.to_material (h : DrivenLoop j X Y θ K A v) (hz : Labels Z)
    (hv : ∀ t, 0 ≤ t → ∀ u,
      HasDerivAt (fun r => X r (Z r u))
        (elasticTerm (v t) (K t) (Z t u) * Real.sin (θ t (Z t u))) t ∧
      HasDerivAt (fun r => Y r (Z r u))
        (-elasticTerm (v t) (K t) (Z t u) * Real.cos (θ t (Z t u))) t) :
    Material j (relabel X Z) (relabel Y Z) (relabel θ Z) (relabel K Z)
      (relFirst v K Z) (relSecond v K Z) (relSpeed v Z) := by
  constructor
  · intro t ht
    exact ⟨hz.wrap ht (h.closed t ht).1,hz.wrap ht (h.closed t ht).2⟩
  · intro t ht u
    rw [relabel,hz.shift t ht,h.turn t ht,relabel]
  · intro t ht
    obtain ⟨hx,hy,ha,hk⟩ := h.smooth t ht
    have hs := hz.smooth t ht
    exact ⟨hx.comp hs,hy.comp hs,ha.comp hs,hk.comp hs⟩
  · exact fun t ht u => mul_pos (h.pos t ht) (hz.pos t ht u)
  · intro t ht u
    obtain ⟨hx,hy⟩ := h.tangent t ht (Z t u)
    constructor
    · apply (hx.comp u (hz.derivative ht u)).congr_deriv
      unfold relSpeed relabel
      ring
    · apply (hy.comp u (hz.derivative ht u)).congr_deriv
      unfold relSpeed relabel
      ring
  · intro t ht u
    apply ((h.curvature t ht (Z t u)).comp u (hz.derivative ht u)).congr_deriv
    unfold relSpeed relabel
    ring
  · intro t ht u
    have hk := ((h.smooth t ht).2.2.2.differentiable (by simp) (Z t u)).hasDerivAt
    apply (hk.comp u (hz.derivative ht u)).congr_deriv
    unfold relSpeed relFirst
    have hp := h.pos t ht
    field_simp
  · intro t ht u
    have h₂ := (contDiff_infty_iff_deriv.mp (h.smooth t ht).2.2.2).2
    have hd := (h₂.differentiable (by simp) (Z t u)).hasDerivAt
    apply ((hd.comp u (hz.derivative ht u)).const_mul ((v t)⁻¹)).congr_deriv
    unfold relSpeed relSecond
    rw [iteratedDeriv_succ,iteratedDeriv_one]
    have hp := h.pos t ht
    field_simp
  · exact hv


end Neumann
end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.Neumann.DrivenLoop.to_material
#print axioms LengthGrowth.TwoEnds.Motion.Neumann.material_length
