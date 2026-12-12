import LengthGrowth.ActualFlow.ReadBudget
import LengthGrowth.ActualFlow.ReadEnergy

/-! Integrable majorants are preserved by a bounded multiplier, without
any differentiability in the time variable. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector


namespace sourceBudget

variable {R w η A B : ℝ} {f g : ℝ → ℝ → ℝ}

theorem scale (h : sourceBudget R w η f B) (c : ℝ → ℝ) (hc : ∀ t, |c t| ≤ A) :
    sourceBudget R w η (fun t x => c t * f t x) (A*B) := by
  obtain ⟨H,hi,hb,he⟩ := h
  refine ⟨fun t => A^2*H t,hi.const_mul _,?_,?_⟩
  · rw [integral_const_mul,mul_pow]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  filter_upwards [he] with t ht
  have hn : endNorm (lengthAt R w t) (fun x => c t * f t x) =
      |c t| * endNorm (lengthAt R w t) (f t) := by
    unfold endNorm
    simp_rw [mul_pow]
    rw [integral_const_mul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  rw [hn,mul_left_comm, mul_pow (|c t|)]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hc t) 2) ht
    (sq_nonneg _) (sq_nonneg _)

theorem sub_half (h : sourceBudget R w η f (B/2)) (k : sourceBudget R w η g (B/2))
    (hf : ∀ᵐ t ∂half, MemLp (f t) 2 (endMeasure (lengthAt R w t)))
    (hg : ∀ᵐ t ∂half, MemLp (g t) 2 (endMeasure (lengthAt R w t))) (hb : 0 ≤ B) :
    sourceBudget R w η (f-g) B := by
  have he := h.sub k hf hg
  rw [show 2*((B/2)^2+(B/2)^2) = B^2 by ring,Real.sqrt_sq hb] at he
  exact he

end sourceBudget

variable {a : Profile} {R η C K ρ M N : ℝ} {k w v : ℝ → ℝ}
variable {D J F T : ℝ}

namespace ReadFamily

variable (S : ReadFamily a R D η K M N J ρ F T)
variable {g j : Forcing}

def factor (g : Forcing) (t : ℝ) := (stretch (lengthAt R a.w t) (S.offset g t))⁻¹ ^ 4 - 1
def top (g : Forcing) (t : ℝ) := S.init.P.pathJet g t 4
def principal (g : Forcing) (t x : ℝ) := S.factor g t * S.top g t x
def low (g : Forcing) := S.source g + S.principal g

theorem principal_mem (g : Forcing) (t : ℝ) :
    MemLp (S.principal g t) 2 (endMeasure (lengthAt R a.w t)) :=
  (S.init.P.fourth_mem S.init.modes g t).const_mul _

theorem top_budget (hg : readBall a R D η K M N J ρ g) :
    sourceBudget R a.w η (S.top g) (2*S.amount g) := by
  have he := S.init.P.pathJet_energy (S.domain.bounds S.init.modes) g (S.domain.small hg) 4
  refine ⟨_,he.1,?_,Eventually.of_forall (fun _ => le_rfl)⟩
  rw [amount,readAmount, ← mul_assoc]
  exact he.2

theorem top_difference (hg : readBall a R D η K M N J ρ g)
    (hj : readBall a R D η K M N J ρ j) :
    sourceBudget R a.w η (S.top g - S.top j) (2*readCost K M N S.init.C*‖g-j‖) := by
  have he := S.init.P.pathJet_energy_diff (S.domain.bounds S.init.modes) g j
    (S.domain.small hg) (S.domain.small hj) 4
  exact ⟨_,he.1,he.2,Eventually.of_forall (fun _ => le_rfl)⟩

end ReadFamily

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.sourceBudget.scale
#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.top_difference
