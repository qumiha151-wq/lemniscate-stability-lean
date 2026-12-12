import LengthGrowth.ActualFlow.RowsEvaluation
import LengthGrowth.ActualFlow.RowsBound
import LengthGrowth.ActualFlow.RowsRealKernel
noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows

open Quarter Matching
set_option maxHeartbeats 950000

def lower (d : D) : ℝ := ‖d.val 0‖ + ‖d.val 1‖ + ‖d.val 2‖

def OrderTwo (T : D →L[ℂ] H) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ d : D, ‖T d‖ ≤ C * lower d

def Realizable (f : D → ℝ → ℂ) : Prop :=
  ∃ T : D →L[ℂ] H, IsCompactOperator T ∧ OrderTwo T ∧ ∀ d : D, ⇑(T d) =ᵐ[half] f d

theorem lower_bound (i : Fin 4) (hi : i.val ≤ 2) (d : D) :
    ‖d.val i.castSucc‖ ≤ lower d := by
  have p := norm_nonneg (d.val 0)
  have q := norm_nonneg (d.val 1)
  have r := norm_nonneg (d.val 2)
  unfold lower
  fin_cases i
  · change ‖d.val 0‖ ≤ _
    linarith
  · change ‖d.val 1‖ ≤ _
    linarith
  · change ‖d.val 2‖ ≤ _
    linarith
  · exact False.elim (by exact absurd hi (by decide))

theorem Realizable.add {f g : D → ℝ → ℂ} (h : Realizable f) (k : Realizable g) :
    Realizable (fun d s => f d s + g d s) := by
  obtain ⟨S,hS,⟨A,hA,h₁⟩,hs⟩ := h
  obtain ⟨T,hT,⟨B,hB,h₂⟩,ht⟩ := k
  refine ⟨S + T,hS.add hT,⟨A+B,add_nonneg hA hB,fun d => ?_⟩,fun d => ?_⟩
  · rw [add_mul]
    exact (norm_add_le (S d) (T d)).trans (add_le_add (h₁ d) (h₂ d))
  · filter_upwards [Lp.coeFn_add (S d) (T d),hs d,ht d] with s he ea eb
    exact he.trans (congrArg₂ (· + ·) ea eb)

theorem local_term (i : Fin 4) (hi : i.val ≤ 2) {b : ℝ → ℝ}
    (hb : Continuous b) (he : Decays b) :
    Realizable (fun d s => (b s : ℂ) * d.val i.castSucc s) := by
  obtain ⟨C,hC⟩ := he 0
  simp only [iteratedDeriv_zero] at hC
  have nn : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0 le_rfl)
  obtain ⟨T,hT,ha⟩ := coefficient_compact i hb hC
  exact ⟨T,hT,⟨C,nn,fun d => (weight_estimate hC _ _ (ha d)).trans
    (mul_le_mul_of_nonneg_left (lower_bound i hi d) nn)⟩,ha⟩

def localPart (a : Profile) (d : D) (s : ℝ) : ℂ :=
  (c₂ (profileState a s) : ℂ) * d.val 2 s +
  (c₁ (profileState a s) : ℂ) * d.val 1 s +
  (c₀ (profileState a s) : ℂ) * d.val 0 s

theorem local_compact {a : Profile} (h : Localized a) : Realizable (localPart a) := by
  have ck := a.smooth.1.continuous
  have cp := a.smooth.2.1.continuous
  have cf := a.smooth.2.2.1.continuous
  have cg := a.smooth.2.2.2.continuous
  have h₂ := local_term 2 (by decide) (by simp [c₂,profileState]; fun_prop) h.second
  have h₁ := local_term 1 (by decide) (by simp [c₁,profileState]; fun_prop) h.first
  have h₀ := local_term 0 (by decide) (by simp [c₀,profileState]; fun_prop) h.zeroth
  exact (h₂.add h₁).add h₀

/-- Pass a compact operator on the forcing space through the zeroth coordinate. -/
theorem integral_term (f : H → ℝ → ℂ) (T : H →L[ℂ] H) (hT : IsCompactOperator T)
    (he : ∀ g : H, ⇑(T g) =ᵐ[half] f g) : Realizable (fun d => f (d.val 0)) := by
  refine ⟨T.comp (coordL 0),hT.comp_clm _,⟨‖T‖,norm_nonneg _,fun d => ?_⟩,fun d => he _⟩
  exact (T.le_opNorm (d.val 0)).trans (mul_le_mul_of_nonneg_left
    (lower_bound 0 (by decide) d) (norm_nonneg _))

end LengthGrowth.RotatingFront.Rows

#print axioms LengthGrowth.RotatingFront.Rows.local_compact
#print axioms LengthGrowth.RotatingFront.Rows.integral_term
