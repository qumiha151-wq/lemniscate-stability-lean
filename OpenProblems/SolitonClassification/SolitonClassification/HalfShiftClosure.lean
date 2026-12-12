import SolitonClassification.HalfShiftGap
import SolitonClassification.HalfShiftSupport
import SolitonClassification.HalfShiftTranslation

noncomputable section
open Real
namespace ClosedSimilarity.HalfShift

/-- Scalar test of the equation against the unit tail u. The complementary
term is paired with u-L. Orthogonality to C and Q controls the part paired
with L by a test against the odd-frequency components. -/
structure TestData (A : FrequencyData) where
  support : SupportData A
  projection : Projection
  translation : Translation
  test : ℝ
  complementary : ℝ
  projected : ℝ
  split : test = complementary + projected
  onComplement : |complementary| ≤ 400*projection.D*(support.H + |translation.h| * A.m)
  onProjection : |projected| ≤ 75.3*(projection.alpha*A.m + projection.beta*support.Q)
  energy : EnergyData A.W test

namespace TestData
variable {A : FrequencyData} (T : TestData A)

private theorem joint_cauchy (pp : 0 < A.P) :
    400*T.projection.D*T.support.H + 75.3*T.projection.beta*T.support.Q ≤
      400*A.W*(0.096*√(T.projection.D^2+1.50*(0.154*T.projection.beta)^2)) := by
  let D := T.projection.D
  let b := T.projection.beta
  have cs := cauchy_pair (400*D) (75.3*b) T.support.H T.support.Q
  have cb : (400*D)^2+(75.3*b)^2 ≤ 400^2*(D^2+1.50*(0.154*b)^2) := by
    linarith only [sq_nonneg b]
  have prod := mul_le_mul cb (T.support.joint_bound pp) (by positivity) (by positivity)
  have wp := A.wp
  apply le_of_sq_le_sq _ (by positivity)
  refine (cs.trans prod).trans_eq ?_
  change _ = (400*A.W*(0.096*√(D^2+1.50*(0.154*b)^2)))^2
  rw [mul_pow (400*A.W),mul_pow (0.096:ℝ) (√(D^2+1.50*(0.154*b)^2)),sq_sqrt (by positivity)]
  ring

/-- Upper bound from the two orthogonal tests. -/
theorem upper (pp : 0 < A.P) : |T.test| < 63*A.W := by
  obtain ⟨wp,_,_,m⟩ := A.norm_bounds pp
  have tr := mul_le_mul T.translation.translation_bound.le m A.mp (by norm_num)
  have d : T.projection.D ≤ 1 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [T.projection.unit,sq_nonneg T.projection.s]
  have small := mul_le_mul d tr (mul_nonneg (abs_nonneg _) A.mp) (by norm_num)
  have alpha := mul_le_mul_of_nonneg_left m T.projection.ap
  have total := mul_le_mul_of_nonneg_left T.projection.combined wp.le
  rw [T.split]
  refine (abs_add_le _ _).trans_lt ?_
  linarith only [T.onComplement,T.onProjection,small,alpha,total,T.joint_cauchy pp,
    mul_nonneg T.projection.ap wp.le,wp]

include T in
theorem contradiction (pp : 0 < A.P) : False := by
  have wp := (A.norm_bounds pp).1
  linarith only [T.upper pp,T.energy.lower wp,neg_le_abs T.test,wp]

end TestData

theorem zero_even (A : FrequencyData) (pn : 0 ≤ A.P)
    (test : 0 < A.P → Nonempty (TestData A)) : A.P = 0 ∧ A.m = 0 := by
  have p : A.P = 0 := by
    by_contra bad
    have pos := lt_of_le_of_ne pn (Ne.symm bad)
    exact (test pos).elim (fun T => T.contradiction pos)
  have split := A.split
  rw [p] at split
  have zero : 16*π^2*A.m^2 ≤ 0 := by
    linarith only [A.angle,split,sq_nonneg A.W]
  refine ⟨p,?_⟩
  by_contra bad
  exact zero.not_gt (mul_pos (by positivity) (sq_pos_of_ne_zero bad))

/-- If the even equation reduces to j Cₑ + b Qₑ = 0 when the even angle
vanishes, the second-harmonic separation forces both coefficients to vanish.
The similarity center then lies on the horizontal axis. -/
theorem scalar_closure (A : FrequencyData) (pn : 0 ≤ A.P)
    (test : 0 < A.P → Nonempty (TestData A))
    (C : Columns) {j b x y : ℝ} (coeffJ : C.alpha = |j|) (coeffB : C.beta = |b|)
    (offset : j = y-b*x) (even : A.P = 0 → A.m = 0 → C.second = 0) :
    A.P = 0 ∧ A.m = 0 ∧ j = 0 ∧ b = 0 ∧ y = 0 := by
  obtain ⟨p,m⟩ := zero_even A pn test
  obtain ⟨jc,bc⟩ := C.independent (even p m).le
  have jz := abs_eq_zero.mp (coeffJ.symm.trans jc)
  have bz := abs_eq_zero.mp (coeffB.symm.trans bc)
  rw [jz,bz,zero_mul,sub_zero] at offset
  exact ⟨p,m,jz,bz,offset.symm⟩

end ClosedSimilarity.HalfShift
#print axioms ClosedSimilarity.HalfShift.scalar_closure
