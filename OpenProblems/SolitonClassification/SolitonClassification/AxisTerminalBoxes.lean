import SolitonClassification.AxisMatrixCertificate
import SolitonClassification.AxisJointSteps

/-! Real shooting entries obtained from fixed-grid boxes at the moving endpoint. -/
namespace ClosedSimilarity.AxisReturn.MatrixCertificate
open SolitonClassification.Rotating SolitonClassification.Reflected
open Sixfold (basis)
set_option maxHeartbeats 1000000

def timeEntries (b : Box) : Vector FixedBall 3 :=
  let k := boxFn b 0
  let p := boxFn b 2
  let cube := FixedBall.mul mesh (FixedBall.mul mesh k k) k
  ⟨#[FixedBall.add (FixedBall.neg (FixedBall.divNat cube 2)) (FixedBall.neg p),
      FixedBall.add (FixedBall.ofRat mesh 1) (FixedBall.mul mesh k p),k],rfl⟩

def positionEntries (w : Box) : Vector FixedBall 3 :=
  ⟨#[FixedBall.scale 8 (boxFn w 1), boxFn w 3, boxFn w 5],rfl⟩

def jacBall (b d k : Box) (i j : Fin 3) : FixedBall :=
  if j=0 then (positionEntries d)[i.val] else if j=1 then (positionEntries k)[i.val]
    else (timeEntries b)[i.val]

theorem jacBall_sound (u : Triple) {b d k : Box}
    (hb : BoxContains b (rotatingTrajectory (seed u) (u 2)))
    (hd : BoxContains d (column u (basis 0) (u 2)))
    (hk : BoxContains k (column u (basis 1) (u 2))) (i j : Fin 3) :
    (jacBall b d k i j).Contains mesh (endpointColumn u (basis j) i) := by
  let z := rotatingTrajectory (seed u) (u 2)
  have hs : 0<mesh := by norm_num [mesh]
  have c2 : seedMap (basis 2)=0 := by ext j;fin_cases j <;> simp [seedMap,basis]
  have w2 : column u (basis 2) (u 2)=0 := by simp [column,c2]
  have time : endpointColumn u (basis 2)=![-(z 0)^3/2-z 2,1+z 0*z 2,z 0] := by
    simp only [endpointColumn,w2]
    ext m;fin_cases m <;> simp [physicalPart,basis,z]
  have pos (j : Fin 3) (hj : basis j 2=0) (q : Box) (hq : BoxContains q (column u (basis j) (u 2))) (l : Fin 3) :
      (positionEntries q)[l.val].Contains mesh (endpointColumn u (basis j) l) := by
    fin_cases l
    · simpa [positionEntries,endpointColumn,physicalPart,hj] using FixedBall.contains_scale 8 (hq 1)
    · simpa [positionEntries,endpointColumn,physicalPart,hj] using hq 3
    · simpa [positionEntries,endpointColumn,physicalPart,hj] using hq 5
  fin_cases j
  · simpa [jacBall] using pos 0 (by simp [basis]) d hd i
  · simpa [jacBall] using pos 1 (by simp [basis]) k hk i
  · change (jacBall b d k i 2).Contains mesh (endpointColumn u (basis 2) i)
    rw [time]
    have hcube := FixedBall.contains_mul hs (FixedBall.contains_mul hs (hb 0) (hb 0)) (hb 0)
    fin_cases i
    · have h := FixedBall.contains_add (FixedBall.contains_neg (FixedBall.contains_divNat hs hcube 2))
        (FixedBall.contains_neg (hb 2))
      simpa [jacBall,timeEntries,z,pow_succ,neg_div,sub_eq_add_neg] using h
    · have h := FixedBall.contains_add (FixedBall.contains_ofRat hs (1:ℚ)) (FixedBall.contains_mul hs (hb 0) (hb 2))
      simpa [jacBall,timeEntries,z] using h
    · simpa [jacBall,timeEntries,z] using hb 0

def near (b : FixedBall) (x ε : ℚ) : Prop :=
  |(b.center:ℚ)/mesh-x|+(b.radius:ℚ)/mesh≤ε
instance (b : FixedBall) (x ε : ℚ) : Decidable (near b x ε) := inferInstanceAs (Decidable (_≤_))

theorem near_sound {b : FixedBall} {v : ℝ} {x ε : ℚ}
    (hv : b.Contains mesh v) (hb : near b x ε) : |v-(x:ℝ)|≤(ε:ℝ) := by
  change |v-(((b.center:ℚ)/mesh:ℚ):ℝ)|≤(((b.radius:ℚ)/mesh:ℚ):ℝ) at hv
  have h := abs_sub_le v (((b.center:ℚ)/mesh:ℚ):ℝ) (x:ℝ)
  have q := (Rat.cast_le (K:=ℝ)).mpr hb
  push_cast at hv h q
  linarith

#print axioms jacBall_sound
#print axioms near_sound
end ClosedSimilarity.AxisReturn.MatrixCertificate

