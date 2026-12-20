import SolitonClassification.Transverse.FieldBounds

/-! # Uniformity of all bounded coordinates including the lifted periodic primitive -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Ray

namespace Sample

theorem time (x : Sample) : |x.t| ≤ rightTime := by
  rw [abs_of_nonneg x.i.1]
  exact x.i.2

theorem point : Bounded (fun x => x.p.flow.Y x.t) :=
  bound (2+rightTime) fun x => (x.p.z.origin.point_bound x.t).trans (by gcongr;exact x.time)

theorem force : Bounded (fun x => (x.p.flow.F x.t:ℂ)) := by
  apply bound (2+rightTime)
  intro x
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact (x.p.z.origin.force_bound x.t).trans (by gcongr;exact x.time)

theorem along : Bounded (fun x => (x.p.support x.t:ℂ)) := by
  obtain ⟨C,k,a⟩ := point
  exact ⟨C,k,fun x => by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (x.p.support_bound _).trans (a _)⟩

theorem stress : Bounded (fun x => x.p.flow.W x.t) := by
  apply bound (2+(2+rightTime)*rightTime)
  intro x
  have d := right_pos
  exact (x.p.z.origin.stress_bound x.t).trans (by gcongr <;> exact x.time)

theorem scale_sq : Bounded (fun x => (x.p.flow.r x.t:ℂ)^2) := by
  obtain ⟨C,k,a⟩ := stress
  refine bound (2*C) fun x => ?_
  rw [← Complex.ofReal_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _),x.p.flow.r_sq]
  exact mul_le_mul_of_nonneg_left (a _) (by norm_num)

theorem tangent : Bounded (fun x => x.p.flow.T x.t) :=
  bound 1 fun x => (x.p.flow.unit x.t).le

theorem axis : Bounded (fun x => x.p.flow.e x.t) :=
  bound 1 fun x => (x.p.flow.e_unit (x.p.live x.i)).le

theorem m : Bounded (fun x => (x.p.flow.m x.t:ℂ)) :=
  bound 1 fun x => by simpa using x.p.flow.m_bound (x.p.live x.i)

theorem v : Bounded (fun x => (x.p.flow.v x.t:ℂ)) :=
  bound 1 fun x => by simpa using x.p.flow.v_bound (x.p.live x.i)

theorem oval : Bounded (fun x => (excess (x.p.z.phase x.t):ℂ)) := by
  obtain ⟨C,j,k⟩ := periodic_scalar
    (continuous_iff_continuousAt.mpr fun t => (excess_d t).continuousAt) excess_p
  exact ⟨C,j,fun x => by simpa using k (x.p.z.phase x.t)⟩

end Sample

end Ray

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Ray.Sample.oval
#print axioms ClosedSimilarity.Limits.Ray.Sample.scale_sq
