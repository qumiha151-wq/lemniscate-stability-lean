import SolitonClassification.Limits.FirstReturn

/-! # Restrict the analytic family to the side of the physical parameter -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Branch
open Phased

namespace Family
variable {q : ℝ} (f : Family q)

def angleAt (e : ℝ) := angle e (f.wave e)

def Domain (e : ℝ) : Prop :=
  Regular e (f.offset e) (f.wave e) ∧ f.angleAt e*q<0 ∧ f.param (f.angleAt e)=e

theorem sign : ∀ᶠ e in 𝓝 0, 0<e → f.angleAt e*q<0 := by
  have h := ((avg.continuous.comp spin_cd.continuous).tendsto _).comp
    f.analytic_wave.continuousAt.tendsto
  have v := ((h.const_mul cycle).mul_const q)
  simp only [Function.comp_def,f.at_zero,avg_spin] at v
  have n : cycle*(-q/3)*q<0 := by
    rw [mul_assoc]
    exact mul_neg_of_pos_of_neg cycle_pos (by nlinarith [f.root,γ_pos])
  filter_upwards [v.eventually_lt_const n] with e j
  intro i
  rw [angleAt,angle,mul_assoc]
  exact mul_neg_of_pos_of_neg i j

theorem domain : ∀ᶠ e in 𝓝 0, 0<e → f.Domain e := by
  filter_upwards [f.solves,f.sign,f.left] with e j k l
  exact fun i => ⟨j i,k i,l⟩

def Models (p : Profile) : Prop :=
  ∃ (g : p.slow.Chart) (e : ℝ) (b : f.Domain e), Fitted g b.1.toArc

theorem identifies {p : Profile} (i : f.Models p) {t : ℝ} (j : Returns p t) :
    t*q<0 ∧ f.Domain (f.param t) ∧
      ∃ (g : p.slow.Chart) (b : f.Domain (f.param t)), Fitted g b.1.toArc := by
  obtain ⟨g,e,b,k⟩ := i
  have a : t=f.angleAt e := k.returns j
  have l : f.param t=e := a ▸ b.2.2
  rw [l]
  exact ⟨a ▸ b.2.1,b,g,b,k⟩

end Family

end Branch

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Branch.Family.domain
#print axioms ClosedSimilarity.Limits.Branch.Family.identifies
