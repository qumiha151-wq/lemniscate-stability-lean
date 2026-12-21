import LengthGrowth.TwoEnds.ClosingSystem

/-! # Uniform scalar and forcing system for every turning number and comparable large lengths -/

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

def UniformSystem (K : ArmModel a) (η : ℝ) : Prop :=
  ∃ L C D M N : ℝ, 5 ≤ L ∧ 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ M ∧ 0 ≤ N ∧
    ∀ l m, L ≤ l → L ≤ m → m ≤ 4*l → ∀ n : ℤ,
      Nonempty (System K l m η C D M N n)

theorem system_of_reference (h : Matching.Front a) (k : η ≤ 1/8)
    (r : UniformInverse a.w η (ReferenceLaw K)) : UniformSystem K η := by
  have hw : 0 ≤ a.w := by linarith [h.freq.1]
  have hu : a.w ≤ 1 := by linarith [h.freq.2]
  obtain ⟨M,N,b,c,j⟩ := pulses hw hu k
  obtain ⟨D,d,s⟩ := sides h
  obtain ⟨L,C,r₀,u,y⟩ := r
  refine ⟨max L (2 * price D M N * responseCost D C),C,D,M,N,
    r₀.trans (le_max_left _ _),u,d,b,c,fun l m hl hm e n => ?_⟩
  obtain ⟨p,g⟩ := max_le_iff.mp hl
  have q := (max_le_iff.mp hm).1
  have x : 1 ≤ l := by linarith
  have z : 1 ≤ m := by linarith
  obtain ⟨R⟩ := y l m p q
  obtain ⟨T⟩ := traces R u
  obtain ⟨W⟩ := j l x
  obtain ⟨P⟩ := s l x
  obtain ⟨Q⟩ := s m z
  obtain ⟨F⟩ := pulse_source P W x hw d b c
  obtain ⟨V⟩ := reference_coupling P Q W T n u d x e F g
  exact ⟨P,Q,W,F,R,T,V⟩

theorem uniform_closing (K : ArmModel a) (h : Matching.Front a) {ε : ℝ} (e : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < ε ∧ η < 1/8 ∧ UniformSystem K η := by
  obtain ⟨η,b,k,q,r⟩ := reference_inverse K h e
  exact ⟨η,b,k,q,system_of_reference h q.le r⟩

end Closing

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Closing.system_of_reference
#print axioms LengthGrowth.TwoEnds.Closing.uniform_closing
