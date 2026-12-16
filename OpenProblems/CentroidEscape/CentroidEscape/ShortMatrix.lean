import CentroidEscape.ShortTerminal

noncomputable section
open Set Real
open scoped Topology
namespace CentroidEscape.Short
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

abbrev RationalVector3 := Fin 3 → ℚ
abbrev RationalMatrix3 := Fin 3 → Fin 3 → ℚ

def castRationalVector3 (v : RationalVector3) : Fin 3 → ℝ := fun i=>(v i:ℝ)

def checkRationalVectorBound (v : RationalVector3) (η : ℚ) : Bool :=
  decide (0≤η ∧ ∀ i, |v i|≤η)

theorem checkRationalVectorBound_sound {v : RationalVector3} {η : ℚ}
    (hcheck : checkRationalVectorBound v η=true) : ‖castRationalVector3 v‖≤(η:ℝ) := by
  have h : 0≤η ∧ ∀i, |v i|≤η := of_decide_eq_true hcheck
  rw [pi_norm_le_iff_of_nonneg (Rat.cast_nonneg.mpr h.1)]
  intro i
  change ‖(v i:ℝ)‖≤(η:ℝ)
  rw [Real.norm_eq_abs]
  exact_mod_cast h.2 i

/-- Approximate secants with just four decimal places.
    The third column uses the endpoint velocity. -/
def J : RationalMatrix3 := fun i j =>
  if i=0 then (if j=0 then -1821/10000 else if j=1 then -15758/10000 else -1)
  else if i=1 then (if j=0 then -36114/10000 else if j=1 then -32716/10000 else 1725/10000)
  else (if j=0 then -1042/10000 else if j=1 then 165189/10000 else 2251/10000)

def col (j : Fin 3) : Three := fun i => (J i j : ℝ)

def transform (v : Three) : Three :=
  ![(-604*v 0 - 2721*v 1 - 597*v 2)/10000,
    (134*v 0 - 24*v 1 + 613*v 2)/10000,
    (-10101*v 0 + 534*v 1 - 858*v 2)/10000]

theorem transform_bound (v : Three) : ‖transform v‖ ≤ 2 * ‖v‖ := by
  have h (j : Fin 3) : -‖v‖ ≤ v j ∧ v j ≤ ‖v‖ :=
    abs_le.mp (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
  intro j
  rw [Real.norm_eq_abs,abs_le]
  fin_cases j <;> norm_num [transform] <;> constructor <;>
    linarith only [h 0,h 1,h 2,norm_nonneg v]

def matrix : Three →ₗ[ℝ] Three where
  toFun := transform
  map_add' := by
    intro x y
    ext i
    fin_cases i <;> simp [transform] <;> ring
  map_smul' := by
    intro c x
    ext i
    fin_cases i <;> simp [transform] <;> ring

def B := matrix.mkContinuous 2 transform_bound

theorem apply_B (v : Three) : B v=transform v := rfl

theorem injective : Function.Injective B := by
  intro v w h
  rw [apply_B,apply_B] at h
  have a := congrFun h 0
  have b := congrFun h 1
  have c := congrFun h 2
  change (-10101*v 0+534*v 1-858*v 2)/10000=(-10101*w 0+534*w 1-858*w 2)/10000 at c
  norm_num [transform] at a b c
  ext i
  fin_cases i
  · change v 0 = w 0; linarith only [a,b,c]
  · change v 1 = w 1; linarith only [a,b,c]
  · change v 2 = w 2; linarith only [a,b,c]

theorem norm_B (v : Three) : ‖B v‖ ≤ 2 * ‖v‖ := transform_bound v

theorem close_columns (i : Fin 3) : ‖unit i-B (col i)‖ ≤ (1:ℝ)/100 := by
  rw [apply_B,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1/100)]
  intro j
  fin_cases i <;> fin_cases j <;>
    norm_num [unit,transform,J,col,Real.norm_eq_abs,
      show (2:Fin 3)≠0 from by decide,show (2:Fin 3)≠1 from by decide]

end CentroidEscape.Short
#print axioms CentroidEscape.Short.injective
#print axioms CentroidEscape.Short.close_columns
