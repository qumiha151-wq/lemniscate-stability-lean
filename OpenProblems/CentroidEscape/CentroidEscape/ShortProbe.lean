import CentroidEscape.ShortMatrix

noncomputable section
open Set Real
open scoped Topology
namespace CentroidEscape.Short
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

def out (z : Node) : RationalVector3 :=
  ![(z 1:ℚ)/S,4*((z 2:ℚ)/S),64*((z 5:ℚ)/S)]

theorem out_cast (z : Node) :
    castRationalVector3 (out z) = shootingProjection (nodeValue z) := by
  ext i
  fin_cases i <;> simp [out,castRationalVector3,nodeValue,shootingProjection]

theorem pin {p : Three} {z : Node} {v : RationalVector3} (h : p 2=T)
    (e : ‖trace p T-nodeValue z‖ ≤ (1:ℝ)/10^25)
    (a : checkRationalVectorBound (out z-v) (1/(2*10^21))=true) :
    ‖F p-castRationalVector3 v‖ ≤ (1:ℝ)/10^21 := by
  rw [terminal h]
  have w : castRationalVector3 (out z-v)=shootingProjection (nodeValue z)-castRationalVector3 v := by
    rw [← out_cast]
    ext i
    simp [castRationalVector3]
  have r := checkRationalVectorBound_sound a
  rw [w] at r
  norm_num only [Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat] at r
  have q := shootingProjection_lipschitz.norm_sub_le (trace p T) (nodeValue z)
  norm_num only [NNReal.coe_ofNat] at q
  have u := norm_sub_le_norm_sub_add_norm_sub (shootingProjection (trace p T))
    (shootingProjection (nodeValue z)) (castRationalVector3 v)
  linarith only [e,q,u,r]

def predicted (i : Fin 3) : RationalVector3 := fun j => (1/10^17)*J j i

theorem cast_prediction (i : Fin 3) : castRationalVector3 (predicted i) = δ • col i := by
  ext j
  simp [predicted,castRationalVector3,δ,col]

theorem base_error : ‖F seed‖ ≤ (1:ℝ)/10^21 := by
  have h := pin (v:=0) time_param center_result.2 (by decide +kernel)
  rwa [show castRationalVector3 0 = 0 from by ext; simp [castRationalVector3],sub_zero] at h

theorem first_error : ‖F (near 0)-δ • col 0‖ ≤ (1:ℝ)/10^21 := by
  rw [← cast_prediction]
  apply pin _ probe_position
  · decide +kernel
  · simp [near,unit,seed]

theorem second_error : ‖F (near 1)-δ • col 1‖ ≤ (1:ℝ)/10^21 := by
  rw [← cast_prediction]
  apply pin _ probe_curvature
  · decide +kernel
  · simp [near,unit,seed]

end CentroidEscape.Short
#print axioms CentroidEscape.Short.base_error
#print axioms CentroidEscape.Short.first_error
#print axioms CentroidEscape.Short.second_error
