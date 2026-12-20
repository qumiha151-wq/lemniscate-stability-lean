import LengthGrowth.TwoEnds.EvenTrace
import LengthGrowth.ActualFlow.RowsReality

/-! # Compact realization of all three decaying local multipliers -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge Quarter Matching
variable {a : Profile}

def EvenTerm (f : E → ℝ → ℂ) : Prop :=
  ∃ T : E →L[ℂ] H, IsCompactOperator T ∧ LowerOrder T ∧
    (∀ d, ⇑(T d) =ᵐ[half] f d) ∧ ∀ d, realH (T d) = T (realE d)

theorem EvenTerm.add {f g : E → ℝ → ℂ} (hf : EvenTerm f) (hg : EvenTerm g) :
    EvenTerm (fun d s => f d s + g d s) := by
  obtain ⟨T,c,⟨A,a,b⟩,t,r⟩ := hf
  obtain ⟨U,e,⟨B,j,k⟩,u,p⟩ := hg
  refine ⟨T+U,c.add e,⟨A+B,add_nonneg a j,fun d => ?_⟩,fun d => ?_,fun d => ?_⟩
  · rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (b d) (k d))
  · filter_upwards [Lp.coeFn_add (T d) (U d),t d,u d] with s es et eu
    exact es.trans (congrArg₂ (· + ·) et eu)
  · change realH (T d + U d) = T (realE d) + U (realE d)
    rw [map_add,r,p]

theorem even_low (i : Fin 4) (l : i.val ≤ 2) (d : E) : ‖d.val i.castSucc‖ ≤ low d := by
  have h := norm_nonneg (d.val 0)
  have j := norm_nonneg (d.val 1)
  have k := norm_nonneg (d.val 2)
  unfold low
  fin_cases i
  · change ‖d.val 0‖ ≤ _
    linarith
  · change ‖d.val 1‖ ≤ _
    linarith
  · change ‖d.val 2‖ ≤ _
    linarith
  · exact absurd l (by decide)

theorem project_mul (x : ℝ) (y : ℂ) :
    Complex.ofReal ((x : ℂ) * y).re = (x : ℂ) * Complex.ofReal y.re := by
  simp [Complex.mul_re]

theorem even_local_term (i : Fin 4) (l : i.val ≤ 2) {b : ℝ → ℝ}
    (hb : Continuous b) (he : Decays b) :
    EvenTerm (fun d s => (b s : ℂ) * d.val i.castSucc s) := by
  obtain ⟨C,hC⟩ := he 0
  simp only [iteratedDeriv_zero] at hC
  have cn : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0 le_rfl)
  obtain ⟨T,c,h⟩ := weighted_compact (evenRead_continuous i) (evenRead_bound i) hb hC
  have j (d : E) : ⇑(T d) =ᵐ[half] fun s => (b s : ℂ) * d.val i.castSucc s := by
    filter_upwards [h d,evenRead_ae i d] with s hs t
    exact hs.trans (congrArg ((b s : ℂ) * ·) t)
  refine ⟨T,c,⟨C,cn,fun d => (weight_estimate hC _ _ (j d)).trans
    (mul_le_mul_of_nonneg_left (even_low i l d) cn)⟩,j,fun d => ?_⟩
  apply Lp.ext
  filter_upwards [realH_ae (T d),j d,j (realE d),realH_ae (d.val i.castSucc)] with s p q r t
  rw [p,q,r,realE_val,t,project_mul]

def evenLocal (a : Profile) (d : E) (s : ℝ) : ℂ :=
  (c₂ (profileState a s) : ℂ) * d.val 2 s + (c₁ (profileState a s) : ℂ) * d.val 1 s +
    (c₀ (profileState a s) : ℂ) * d.val 0 s

theorem even_local (h : Localized a) : EvenTerm (evenLocal a) := by
  have ck := a.smooth.1.continuous
  have cp := a.smooth.2.1.continuous
  have cf := a.smooth.2.2.1.continuous
  have cg := a.smooth.2.2.2.continuous
  have h₂ := even_local_term 2 (by decide) (by simp [c₂,profileState]; fun_prop) h.second
  have h₁ := even_local_term 1 (by decide) (by simp [c₁,profileState]; fun_prop) h.first
  have h₀ := even_local_term 0 (by decide) (by simp [c₀,profileState]; fun_prop) h.zeroth
  exact (h₂.add h₁).add h₀

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.EvenTerm.add
#print axioms LengthGrowth.TwoEnds.even_local_term
#print axioms LengthGrowth.TwoEnds.even_local
