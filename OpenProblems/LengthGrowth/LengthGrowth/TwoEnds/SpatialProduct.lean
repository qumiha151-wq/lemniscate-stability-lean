import LengthGrowth.TwoEnds.SpatialScalar

/-! # Multiplication of a strongly continuous spatial operator by a scalar field -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

open Join
variable {L : ℝ → ℝ} {w l : ℝ}

variable {m : ℝ}


open Quarter
namespace Cut
variable {A s : ℝ}

variable {F : (Fin 4 → ℝ) → ℝ}

variable {f g : ℝ → ℝ → ℝ}

variable {κ μ : ℝ → ℝ}

variable {P Q : Expression}

theorem Sized.apply (h : Sized κ f) (k : Acts μ P) :
    Acts (fun R => κ R * μ R) (fun A d x => (f A x : ℂ) * P A d x) := by
  obtain ⟨v,C,c,p⟩ := h
  obtain ⟨D,b,q⟩ := k
  refine ⟨C*D,mul_nonneg c b,fun R hr L hc hl => ?_⟩
  obtain ⟨U⟩ := q R hr L hc hl
  obtain ⟨V,a,j,e⟩ := multipliers v (fun t => hr.trans (hl t)) hc (fun t => p R hr (L t) (hl t))
  refine ⟨fun t => (V t).comp (U.T t),fun d => ?_,fun t => ?_,fun t d => ?_⟩
  · exact (Join.continuous_apply V a j).comp (continuous_id.prodMk (U.path d))
  · refine ((V t).opNorm_comp_le _).trans ?_
    rw [mul_mul_mul_comm C D]
    exact mul_le_mul (j t) (U.bound t) (norm_nonneg _) ((norm_nonneg _).trans (j t))
  · filter_upwards [e t (U.T t d),U.formula t d] with x hv hu hx
    rw [ContinuousLinearMap.comp_apply,hv hx,hu hx]

theorem Sized.on_level (h : Sized κ f) (k : Acts level P) :
    Acts κ (fun A d x => (f A x : ℂ) * P A d x) := by
  simpa only [level,mul_one] using h.apply k

theorem Sized.keep (h : Sized level f) (k : Acts κ P) :
    Acts κ (fun A d x => (f A x : ℂ) * P A d x) := by
  simpa only [level,one_mul] using h.apply k

theorem Acts.congr (h : Acts κ P)
    (e : ∀ A : ℝ, 1 ≤ A → ∀ d x, 0 < x → x < A → P A d x = Q A d x) : Acts κ Q := by
  obtain ⟨B,b,k⟩ := h
  refine ⟨B,b,fun R hr L hc hl => ?_⟩
  obtain ⟨U⟩ := k R hr L hc hl
  refine ⟨U.T,U.path,U.bound,fun t d => ?_⟩
  filter_upwards [U.formula t d,half_pos] with x hx s p
  exact (hx p).trans (e _ (hr.trans (hl t)) d x s p)

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.Sized.on_level
#print axioms LengthGrowth.TwoEnds.Cut.Sized.keep
#print axioms LengthGrowth.TwoEnds.Cut.Acts.congr
