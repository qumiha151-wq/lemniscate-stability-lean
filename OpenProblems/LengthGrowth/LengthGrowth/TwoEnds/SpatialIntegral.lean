import LengthGrowth.TwoEnds.SpatialFamilies

/-! # Integration on each moving interval preserves the size after weighting -/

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

theorem Acts.scale (h : Acts κ P) (c : ℂ) :
    Acts κ (fun A d x => c * P A d x) := by
  obtain ⟨C,b,p⟩ := h
  refine ⟨‖c‖*C,mul_nonneg (norm_nonneg _) b,fun R hr L hc hl => ?_⟩
  obtain ⟨U⟩ := p R hr L hc hl
  refine ⟨fun t => c • U.T t,fun d => (continuous_const (y := c)).smul (U.path d),?_,?_⟩
  · intro t
    rw [norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (U.bound t) (norm_nonneg _)
  intro t d
  filter_upwards [Lp.coeFn_smul c (U.T t d),U.formula t d] with x e k hx
  change (c • U.T t d) x = _
  rw [e,Pi.smul_apply,smul_eq_mul,k hx]

def weightedPrim (P : Expression) (A : ℝ) (d : LowJet) (x : ℝ) :=
  (damp x : ℂ) * ∫ r in (0:ℝ)..x, P A d r

theorem Acts.integrate (h : Acts κ P) : Acts κ (weightedPrim P) := by
  obtain ⟨T,k⟩ := weight_primitive
  obtain ⟨C,b,p⟩ := h
  refine ⟨‖T‖*C,mul_nonneg (norm_nonneg _) b,fun R hr L hc hl => ?_⟩
  obtain ⟨U⟩ := p R hr L hc hl
  refine ⟨fun t => T.comp (U.T t),fun d => T.continuous.comp (U.path d),?_,?_⟩
  · intro t
    rw [mul_assoc]
    exact (T.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (U.bound t) (norm_nonneg _))
  intro t d
  filter_upwards [half_pos,k (U.T t d)] with x px e hx
  change T (U.T t d) x = _
  rw [e,weightedPrim,prim]
  congr 1
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le px.le]
  have hsub : volume.restrict (Ioc 0 x) ≤ half := Measure.restrict_mono (fun _ h => h.1) le_rfl
  filter_upwards [ae_mono hsub (U.formula t d),ae_restrict_mem measurableSet_Ioc] with r u g
  exact u (g.2.trans_lt hx)

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.Acts.scale
#print axioms LengthGrowth.TwoEnds.Cut.Acts.integrate
