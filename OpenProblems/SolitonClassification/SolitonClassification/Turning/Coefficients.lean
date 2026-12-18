import SolitonClassification.Turning.Frame

/-! # Exact products of the frame polynomials -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Paired
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Turning

theorem sc_weight (a b : ℝ) (i j : ℤ) (t : ℝ) :
    a*si i t*(b*co j t) = (a*b/2)*(si (i-j) t+si (i+j) t) := by
  rw [show a*si i t*(b*co j t) = a*b*(si i t*co j t) by ring,sc_prod];ring

theorem defect_x (t : ℝ) :
    vx t + wave t*py t =
  0.0000000001248*si 2 t+(-0.0000000112911)*si 4 t+(-0.0000000011548)*si 6 t+(-0.0000000243738)*si 8 t+
  (-0.0000000171649)*si 10 t+(-0.0000000401045)*si 12 t+0.0000000315122*si 14 t+(-0.0000003249889)*si 16 t+
  (-0.000000891864)*si 18 t+0.0000000649816*si 20 t+(-0.0000000035112)*si 22 t := by
  unfold wave vx py
  simp only [add_mul,mul_add,sc_weight]
  norm_num [si_neg,si_z]
  ring

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

theorem defect_y (t : ℝ) :
    vy t - wave t*px t =
  0.000000006217*si 1 t+0.0000000110503*si 3 t+(-0.0000000029262)*si 5 t+(-0.0000000220791)*si 7 t+
  0.0000000373716*si 9 t+0.0000000177388*si 11 t+(-0.0000000244597)*si 13 t+(-0.000000030377)*si 15 t+
  (-0.0000034735909)*si 17 t+0.0000002929552*si 19 t+(-0.0000000210536)*si 21 t+0.0000000011256*si 23 t := by
  unfold wave vy px
  simp only [add_mul,mul_add,sc_weight]
  norm_num [si_neg,si_z]
  ring

end ClosedSimilarity.Turning

#print axioms ClosedSimilarity.Turning.defect_x
#print axioms ClosedSimilarity.Turning.defect_y
