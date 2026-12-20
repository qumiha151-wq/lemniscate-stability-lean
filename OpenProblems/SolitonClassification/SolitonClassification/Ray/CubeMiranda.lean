import SolitonClassification.Ray.SmallCube

/-! # The Poincaré–Miranda theorem for continuous functions of any finite number of variables -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

namespace Cube
variable {ι : Type}
variable [Fintype ι]

theorem miranda {F : Space ι → Space ι} (c : ContinuousOn F (unit ι)) (s : Signs F) :
    ∃ x∈unit ι, F x=0 := by
  have b : IsCompact (unit ι) := isCompact_Icc
  have v : (0:Space ι)∈unit ι := ⟨le_rfl,fun _ => zero_le_one⟩
  obtain ⟨x,h,k⟩ := b.exists_isMinOn ⟨0,v⟩ c.norm
  refine ⟨x,h,?_⟩
  by_contra j
  have l := norm_pos_iff.mpr j
  have p := div_pos l two_pos
  obtain ⟨δ,d,a⟩ := Metric.uniformContinuousOn_iff.mp (b.uniformContinuousOn_of_continuous c) _ p
  obtain ⟨n,m⟩ := exists_nat_one_div_lt d
  rw [←Nat.cast_succ] at m
  obtain ⟨y,q,u⟩ := approx_zero (Nat.succ_pos n) s p
    (fun x h y v t => a _ h _ v (t.trans_lt m))
  have e : ‖F x‖≤‖F y‖ := k q
  linarith only [e,u,l]

def affine (a b x : Space ι) : Space ι := fun i => a i+x i*(b i-a i)

omit [Fintype ι] in
theorem affine_mem {a b x : Space ι} (w : a≤b) (u : x∈unit ι) :
    affine a b x ∈ Icc a b := by
  have p (i) : 0≤x i := u.1 i
  have q (i) : x i≤1 := u.2 i
  constructor
  · exact fun i => le_add_of_nonneg_right (mul_nonneg (p _) (sub_nonneg.mpr (w i)))
  · intro i
    unfold affine
    linarith only [mul_le_of_le_one_left (sub_nonneg.mpr (w i)) (q i)]

end Cube

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Cube.miranda
