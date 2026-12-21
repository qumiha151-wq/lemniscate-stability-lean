import LengthGrowth.TwoEnds.ArmMultipliers

/-! # One formula for the full operator on both arms, including the origin correction -/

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

open Quarter Matching

def armDefect (a : Profile) (d : LowJet) (s : ℝ) : ℂ :=
  (c₂ (profileState a s) : ℂ) * d 2 s + (c₁ (profileState a s) : ℂ) * d 1 s +
    (c₀ (profileState a s) : ℂ) * d 0 s + volterraPart a (d 0) s +
    (a.p s : ℂ) * (Complex.ofReal (-a.p 0) * tag d)

structure ArmModel (a : Profile) where
  T : LowJet →L[ℂ] H
  formula : ∀ d, ⇑(T d) =ᵐ[half] armDefect a d

theorem arm_model (h : Matching.Front a) : Nonempty (ArmModel a) := by
  have ck := a.smooth.1.continuous
  have cp := a.smooth.2.1.continuous
  have cf := a.smooth.2.2.1.continuous
  have cg := a.smooth.2.2.2.continuous
  have t₂ := free_multiplier 2 (by simp [c₂,profileState]; fun_prop) h.localized.second
  have t₁ := free_multiplier 1 (by simp [c₁,profileState]; fun_prop) h.localized.first
  have t₀ := free_multiplier 0 (by simp [c₀,profileState]; fun_prop) h.localized.zeroth
  obtain ⟨T,_,e⟩ := kernel_compact (complex_kernel h.localized)
  have v : BoundedFormula (fun d => volterraPart a (d 0)) :=
    ⟨T.comp (pick 0),fun _ => e _⟩
  obtain ⟨S,j⟩ := (((t₂.add t₁).add t₀).add v).add (free_column h)
  exact ⟨S,j⟩

def farJet (w : ℝ) : Jet →L[ℂ] H :=
  -ContinuousLinearMap.proj 4 - (5/2:ℂ) • ContinuousLinearMap.proj 2 -
    (2:ℂ) • ContinuousLinearMap.proj 0 - (w:ℂ) • ContinuousLinearMap.proj 1

namespace ArmModel
variable (m : ArmModel a)

def op : Jet →L[ℂ] H := farJet a.w + m.T.comp lowJet

theorem even_eq (k : EvenRealization a K) (d : E) : m.T (lowJet d.val) = K d := by
  apply Lp.ext
  filter_upwards [m.formula (lowJet d.val),k.action d] with s p q
  rw [p,q,evenDefect,traceColumn,centerValue_eq]
  rfl

theorem odd_eq (j : Realization a J) (d : D) : m.T (lowJet d.val) = J d := by
  have h : tag (lowJet d.val) = 0 := d.property.2.1
  apply Lp.ext
  filter_upwards [m.formula (lowJet d.val),j.action d] with s p q
  rw [p,q,armDefect,h,mul_zero,mul_zero,add_zero]
  rfl

theorem even_op (k : EvenRealization a K) (d : E) :
    m.op d.val = (farEven a.w + K) d :=
  congrArg (fun f => farEven a.w d + f) (m.even_eq k d)

theorem odd_op (j : Realization a J) (d : D) :
    m.op d.val = (farL a.w + J) d :=
  congrArg (fun f => farL a.w d + f) (m.odd_eq j d)

end ArmModel

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.arm_model
#print axioms LengthGrowth.TwoEnds.ArmModel.even_op
#print axioms LengthGrowth.TwoEnds.ArmModel.odd_op
