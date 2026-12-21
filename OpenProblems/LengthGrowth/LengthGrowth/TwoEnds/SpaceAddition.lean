import LengthGrowth.TwoEnds.PulseEstimate

/-! # Addition of two spatial sections and of their actual center traces -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Join Corrector
open Real
open LengthGrowth.Inflections
namespace Closing

variable {a : Profile} {m l R D C : ℝ} {n : ℤ} {k f g : ℝ → ℝ}

variable {w η A B M N : ℝ} {ψ φ : ℝ → ℝ}

variable {K : ArmModel a}

variable {Y Z : Fields} {F G U V : Forcing} {L : ℝ → ℝ}

theorem boundary_add (u v : Jet) (i : Fin 4) :
    boundary (u+v) i = boundary u i + boundary v i :=
  rep_add _ _ _ _ _ le_rfl

theorem section_sum (Y Z : Fin 5 → Forcing) :
    ∀ᵐ t ∂half, sectionJet (Y+Z) t = sectionJet Y t + sectionJet Z t := by
  filter_upwards [ae_all_iff.mpr fun i => Lp.coeFn_add (Y i) (Z i)] with t ht
  exact funext ht

theorem field_sum (Y Z : Fin 5 → Forcing) :
    ∀ᵐ t ∂half, lowField (Y+Z) t = lowField Y t + lowField Z t := by
  filter_upwards [section_sum Y Z] with t ht
  exact congrArg lowJet ht

theorem section_add {u v : Jet} (h : EndSection A u) (k : EndSection A v) :
    EndSection A (u+v) := by
  obtain ⟨f,m₁,c₁,e₁,d₁,b₁,r₁,s₁⟩ := h
  obtain ⟨g,m₂,c₂,e₂,d₂,b₂,r₂,s₂⟩ := k
  refine ⟨fun i x => f i x + g i x,fun i => (m₁ i).add (m₂ i),
    fun i => (c₁ i).add (c₂ i),?_,fun i => (d₁ i).add (d₂ i),?_,?_,?_⟩
  · have sub : volume.restrict (Ioc 0 A) ≤ half := Measure.restrict_mono (fun _ h => h.1) le_rfl
    filter_upwards [e₁,e₂,ae_mono sub (ae_all_iff.mpr fun i => Lp.coeFn_add (u i) (v i))]
      with x a b e
    intro i
    rw [a,b]
    exact (e i).symm
  · intro i
    simp only [b₁,b₂,boundary_add]
  · simp only [r₁,r₂,zero_add]
  · simp only [s₁,s₂,zero_add]

theorem support_add (h : Supported L F) (k : Supported L G) : Supported L (F+G) := by
  filter_upwards [h,k,Lp.coeFn_add F G] with t u v w
  filter_upwards [u,v,Lp.coeFn_add (F t) (G t)] with x a b e hx
  rw [w,Pi.add_apply,e,Pi.add_apply,a hx,b hx,zero_add]

end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.section_add
#print axioms LengthGrowth.TwoEnds.Closing.field_sum
#print axioms LengthGrowth.TwoEnds.Closing.boundary_add
#print axioms LengthGrowth.TwoEnds.Closing.support_add
