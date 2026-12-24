import Migration.Carrier.RelativeGraph.IntrinsicError

/-! # Pointwise estimates for both defects without restricting the actual slope -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace RelativeGraph

section
open WaveFlow
variable {a b c d p q r z k j i t x u v w e m : ℝ}

theorem flat_bound (p : ℝ) : |flat p| ≤ 1 := by
  rw [flat,abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg p])

/-- The comparison graph is shallow. The actual curvature can be large. -/
structure Scale (c d k p q r z m : ℝ) : Prop where
  unit : c^2+d^2=1
  km : |k|≤m
  slope : |p|≤1
  bend : |q|≤1
  third : |r|≤1
  smallq : |q|≤m^2
  smallr : |r|≤m^2
  smallz : |z|≤m^2

namespace Scale
variable (h : Scale c d k p q r z m)
include h

theorem pos : 0≤m := (abs_nonneg _).trans h.km

theorem cm : |c|≤1 := abs_le.mpr (by constructor <;> nlinarith [h.unit,sq_nonneg d])
theorem dm : |d|≤1 := abs_le.mpr (by constructor <;> nlinarith [h.unit,sq_nonneg c])

theorem qm : |q|≤m := by
  rcases le_total m 1 with l|l
  · exact h.smallq.trans (by nlinarith [h.pos])
  exact h.bend.trans l

theorem rm : |r|≤m := by
  rcases le_total m 1 with l|l
  · exact h.smallr.trans (by nlinarith [h.pos])
  exact h.third.trans l

theorem fm : |tilt c d p|≤2 := by
  unfold tilt
  calc
    _ ≤ |d| + |p| * |c| := by rw [←abs_mul]; exact abs_sub _ _
    _ ≤ 1+1*1 := by gcongr <;> first | exact h.slope | exact h.cm | exact h.dm
    _ = 2 := by norm_num

theorem bm : |weight c d p|≤2 := by
  unfold weight
  calc
    _ ≤ |c| + |p| * |d| := by rw [←abs_mul]; exact abs_add_le _ _
    _ ≤ 1+1*1 := by gcongr <;> first | exact h.slope | exact h.cm | exact h.dm
    _ = 2 := by norm_num

theorem tangent : |tangentError c p| ≤ 2*|tilt c d p| := by
  have b : |d+p*c| ≤ 2 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    calc
      |d| + |p| * |c| ≤ 1+1*1 := by gcongr <;> first | exact h.slope | exact h.cm | exact h.dm
      _ = 2 := by norm_num
  rw [tangent_factor h.unit,abs_mul,abs_mul,abs_neg]
  exact (mul_le_of_le_one_right (by positivity) (flat_bound p)).trans
    (mul_le_mul_of_nonneg_right b (abs_nonneg _))

end Scale

end

/-! ## Pointwise controls for the mixed and square curvature differences -/

section
open WaveFlow
variable {a b c d p q r z k j i t x u v w e m : ℝ}
namespace Scale
variable (h : Scale c d k p q r z m)
include h

theorem mixed : |mixedError d k p q| ≤ 3*m*|tilt c d p| + |RelativeGraph.bend c d k p q| := by
  rw [mixed_factor (c:=c),abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (flat_bound _)).trans
  apply (abs_add_le _ _).trans
  apply le_trans (add_le_add_left (abs_add_le _ _) _)
  simp only [abs_mul]
  have u := h.pos
  calc
    _ ≤ |tilt c d p| * m + 1*|RelativeGraph.bend c d k p q| +
        1*m*(2*|tilt c d p|) := by
      gcongr <;> first | exact h.slope | exact h.km | exact h.qm | exact h.tangent
    _ = _ := by ring

theorem square : |squareError k p q| ≤
    6*m^2*|tilt c d p| + 3*m*|RelativeGraph.bend c d k p q| := by
  rw [square_factor h.unit,abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (flat_bound _)).trans
  apply (abs_add_le _ _).trans
  have u := h.pos
  have v : |weight c d p*k + q*c^2| ≤ 3*m := by
    apply (abs_add_le _ _).trans
    simp only [abs_mul,abs_pow]
    calc
      _ ≤ 2*m+m*1^2 := by gcongr <;> first | exact h.bm | exact h.km | exact h.qm | exact h.cm
      _ = _ := by ring
  have w : |c^2+flat p|≤2 := by
    apply (abs_add_le _ _).trans
    rw [abs_pow]
    nlinarith [h.cm,flat_bound p,abs_nonneg c]
  calc
    _ ≤ (|tilt c d p ^ 2 * k ^ 2| +
        |RelativeGraph.bend c d k p q * (weight c d p * k + q * c^2)|) +
        |q^2 * tangentError c p * (c^2+flat p)| := by gcongr; exact abs_add_le _ _
    _ ≤ |tilt c d p| * 2*m^2 + |RelativeGraph.bend c d k p q| * (3*m) +
        m^2*(2*|tilt c d p|)*2 := by
      simp only [abs_mul,abs_pow]
      have a : |tilt c d p| ^2 ≤ |tilt c d p| * 2 := by nlinarith [h.fm,abs_nonneg (tilt c d p)]
      gcongr <;> first | exact h.tangent | exact h.km | exact h.qm
    _ = _ := by ring

end Scale

end

/-! ## Bounds on the removed graph flux and its derivative -/

section
open WaveFlow
variable {a b c d p q r z k j i t x u v w e m : ℝ}
namespace Scale
variable (h : Scale c d k p q r z m)
include h

theorem gx : |gaugeX p q r| ≤ 28*m^2 := by
  have v := h.pos
  have f : |q^3| ≤ m^2 := by
    rw [abs_pow,pow_succ]
    exact (mul_le_of_le_one_right (by positivity) h.bend).trans
      (pow_le_pow_left₀ (abs_nonneg _) h.qm _)
  have y : |q^3+2*p*q*r| ≤ 3*m^2 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ m^2+2*1*m*m := by gcongr <;> first | exact h.slope | exact h.qm | exact h.rm
      _ = _ := by ring
  have z : |gaugeX p q r| ≤ |4*(q^3+2*p*q*r)| + |16*p^2*q^3| := by
    apply (abs_sub _ _).trans
    simp only [abs_div]
    exact add_le_add
      (div_le_self (abs_nonneg _) (by
        rw [abs_of_pos (by positivity)]; exact one_le_pow₀ (by linarith [sq_nonneg p])))
      (div_le_self (abs_nonneg _) (by
        rw [abs_of_pos (by positivity)]; exact one_le_pow₀ (by linarith [sq_nonneg p])))
  apply z.trans
  rw [abs_mul,abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<4),
    abs_of_pos (by norm_num : (0:ℝ)<16)]
  calc
    _ ≤ 4*(3*m^2)+16*1^2*m^2 := by gcongr; exact h.slope
    _ = _ := by ring

theorem ga : |gauge p q| ≤ 4*m := by
  unfold gauge
  rw [abs_div]
  apply (div_le_self (abs_nonneg _) (by
    rw [abs_of_pos (by positivity)]; exact one_le_pow₀ (by linarith [sq_nonneg p]))).trans
  rw [abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<4),sq]
  calc
    _ ≤ 4*1*(1*m) := by gcongr <;> first | exact h.slope | exact h.bend | exact h.qm
    _ = _ := by ring

end Scale

end

/-! ## The defect flux and lower order terms -/

section
open WaveFlow
variable {a b c d p q r z k j i t x u v w e m : ℝ}
namespace Scale
variable (h : Scale c d k p q r z m)
include h

theorem flux_control : |flux c d k p q| ≤
    14*m^2*|tilt c d p| + 4*m*|RelativeGraph.bend c d k p q| := by
  rw [flux_factor]
  apply (abs_sub _ _).trans
  have u := h.pos
  simp only [abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<4),
    abs_of_pos (by norm_num : (0:ℝ)<3/2)]
  calc
    _ ≤ 4*m*1*(3*m*|tilt c d p| + |RelativeGraph.bend c d k p q|) +
        3/2*|tilt c d p| * m^2 := by
      gcongr <;> first | exact h.qm | exact h.cm | exact h.mixed | exact h.km
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg m) (abs_nonneg (tilt c d p))]

theorem source_tail : |2*r*p*q*flat p^2-z*(c^2+flat p)+gaugeX p q r-5/2*q^3*flat p^3| ≤
    35*m^2 := by
  have u := h.pos
  have f : |c^2+flat p| ≤ 2 :=
    (abs_add_le _ _).trans (by rw [abs_pow]; nlinarith [h.cm,abs_nonneg c,flat_bound p])
  have g : |q| ^3 ≤ m^2 := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (by positivity) h.bend).trans
      (pow_le_pow_left₀ (abs_nonneg _) h.qm _)
  apply (abs_sub _ _).trans
  apply le_trans (add_le_add_left (abs_add_le _ _) _)
  apply le_trans (add_le_add_left (add_le_add_left (abs_sub _ _) _) _)
  simp only [abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (by norm_num : (0:ℝ)<5/2)]
  calc
    _ ≤ 2*m*1*m*1^2 + m^2*2 + 28*m^2 + 5/2*m^2*1^3 := by
      gcongr <;> first | exact h.rm | exact h.slope | exact h.qm | exact h.smallz | exact h.gx | exact flat_bound p
    _ ≤ _ := by nlinarith [sq_nonneg m]

end Scale

end

/-! ## Relative errors require only two height derivatives and a curvature scale -/

section
open WaveFlow
variable {a b c d p q r z k j i t x u v w e m : ℝ}
namespace Scale
variable (h : Scale c d k p q r z m)
include h

theorem source_control : |source c d k p q r z| ≤
    112*m^2*|tilt c d p| + 18*m*|RelativeGraph.bend c d k p q| := by
  have u := h.pos
  have b : |q*(1-5/2*c^2)| ≤ 4 := by
    rw [abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) h.bend).trans
    apply (abs_sub _ _).trans
    rw [abs_one,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<5/2)]
    nlinarith [h.cm,abs_nonneg c]
  have g : |2*r*c^2-gauge p q| ≤ 6*m := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ 2*m*1^2+4*m := by gcongr <;> first | exact h.rm | exact h.cm | exact h.ga
      _ = _ := by ring
  rw [source_factor h.unit]
  apply (abs_add_le _ _).trans
  apply le_trans (add_le_add_left (abs_add_le _ _) _)
  rw [abs_mul,abs_mul (_-gauge p q),abs_mul (tangentError c p)]
  calc
    _ ≤ 4*(6*m^2*|tilt c d p| + 3*m*|RelativeGraph.bend c d k p q|) +
        6*m*(3*m*|tilt c d p| + |RelativeGraph.bend c d k p q|) +
        2*|tilt c d p| * (35*m^2) := by
      gcongr <;> first | exact h.square | exact h.mixed | exact h.tangent | exact h.source_tail
    _ = _ := by ring

theorem combined : |flux c d k p q| + |source c d k p q r z| ≤
    126*m^2*|tilt c d p| + 22*m*|RelativeGraph.bend c d k p q| := by
  exact (add_le_add h.flux_control h.source_control).trans (by apply le_of_eq; ring)

end Scale

end

end RelativeGraph

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.RelativeGraph.flat_bound
#print axioms MigrationGeometry.Carrier.RelativeGraph.Scale.tangent
#print axioms MigrationGeometry.Carrier.RelativeGraph.Scale.qm
#print axioms MigrationGeometry.Carrier.RelativeGraph.Scale.rm
#print axioms MigrationGeometry.Carrier.RelativeGraph.Scale.mixed
#print axioms MigrationGeometry.Carrier.RelativeGraph.Scale.square
#print axioms MigrationGeometry.Carrier.RelativeGraph.Scale.gx
#print axioms MigrationGeometry.Carrier.RelativeGraph.Scale.ga
#print axioms MigrationGeometry.Carrier.RelativeGraph.Scale.flux_control
#print axioms MigrationGeometry.Carrier.RelativeGraph.Scale.source_tail
#print axioms MigrationGeometry.Carrier.RelativeGraph.Scale.source_control
#print axioms MigrationGeometry.Carrier.RelativeGraph.Scale.combined
