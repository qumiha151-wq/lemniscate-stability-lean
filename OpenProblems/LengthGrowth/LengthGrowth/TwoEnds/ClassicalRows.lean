import LengthGrowth.TwoEnds.UncutDifference

/-! # The exact spatial formula agrees with the anchored first variation on smooth data -/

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

variable {u : ℝ → ℝ}

variable {v : ℝ → ℝ} {d : LowJet}

structure Represents (A : ℝ) (d : LowJet) (v : ℝ → ℝ) : Prop where
  origin : tag d = (v 0 : ℂ)
  interior : ∀ᵐ x ∂half, x < A → d 0 x = (v x : ℂ) ∧
    d 1 x = Complex.ofReal (deriv v x) ∧ d 2 x = Complex.ofReal (deriv (deriv v) x)

theorem Represents.primitive (e : Represents A d v) (u : ℝ → ℝ) (hs : 0 ≤ s) (k : s < A) :
    primitivePart u d s =
      Complex.ofReal (∫ r in (0:ℝ)..s, (deriv (deriv u) r + u r^3) * v r) := by
  rw [primitivePart,← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le hs]
  have sub : volume.restrict (Ioc 0 s) ≤ half := Measure.restrict_mono (fun _ h => h.1) le_rfl
  filter_upwards [ae_mono sub e.interior,ae_restrict_mem measurableSet_Ioc] with r hr hx
  rw [(hr (hx.2.trans_lt k)).1,bulk,(sample_entries u r).2.2.1,
    (sample_entries u r).1,Complex.ofReal_mul]

theorem Represents.row_eq (e : Represents A d v) (hu : u 0 = 0) (w : ℝ) :
    ∀ᵐ x ∂half, x < A →
      row w (deriv u 0) u d x = Complex.ofReal (anchoredLinear u v x - farOperator w v x) := by
  filter_upwards [e.interior,half_pos] with x h hx b
  obtain ⟨z,p,q⟩ := h b
  obtain ⟨i,j,k,g⟩ := sample_entries u x
  rw [trace_correction hu]
  simp only [row,e.primitive u hx.le b,e.origin,z,p,q,second,first,zeroth,slope,i,j,k,g,
    linearized,Quarter.variation,farOperator]
  push_cast
  ring

theorem truncation_germ (a : Profile) (hA : 1 ≤ A) : truncated a A =ᶠ[𝓝 0] a.k := by
  filter_upwards [gt_mem_nhds (show 0 < A/8 by linarith)] with r hr
  rw [truncated,core_one hA (le_of_lt hr),one_mul]
  ring

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.Represents.row_eq
#print axioms LengthGrowth.TwoEnds.Cut.truncation_germ
