import SolitonClassification.Rotating.FloquetPencil

namespace SolitonClassification.Rotating.RationalRotationFiftyPencil
open Matrix Set SolitonClassification.Rotating
open SolitonClassification.Rotating.FloquetPencil (Four detFour detFour_contains)

def plus : Four ℚ := ![![(13642047982125045:ℚ)/10^14,(2938702123847343:ℚ)/10^14,(384068071984046:ℚ)/10^14,(-13929493707063934:ℚ)/10^14],
  ![(-18408767148183744:ℚ)/10^14,(-4108950808583617:ℚ)/10^14,(-521157553112257:ℚ)/10^14,(19415786077794644:ℚ)/10^14],
  ![(-4019864780396091:ℚ)/10^14,(-739213168717951:ℚ)/10^14,(-94248114000142:ℚ)/10^14,(3555346859290386:ℚ)/10^14],
  ![(5397145440263064:ℚ)/10^14,(1155351551289940:ℚ)/10^14,(154702466743395:ℚ)/10^14,(-5482970322414021:ℚ)/10^14]]

def minus : Four ℚ := ![![(-577044895875931:ℚ)/10^14,(772724476918838:ℚ)/10^14,(159955324937599:ℚ)/10^14,(-3398773150872303:ℚ)/10^14],
  ![(-454658567791173:ℚ)/10^14,(-1033025141702195:ℚ)/10^14,(174032933004831:ℚ)/10^14,(4605886757098377:ℚ)/10^14],
  ![(1328185648704188:ℚ)/10^14,(-297677399142924:ℚ)/10^14,(-255069478185990:ℚ)/10^14,(1325793308020257:ℚ)/10^14],
  ![(2292061242747896:ℚ)/10^14,(-120627632967341:ℚ)/10^14,(-590603619016062:ℚ)/10^14,(480317268152550:ℚ)/10^14]]

def ball (x : ℚ) : RationalBall := ⟨x,2/10^12⟩
def pencilBall (x : ℚ) (i j : Fin 4) := RationalBall.add (ball (plus i j))
    (RationalBall.neg (RationalBall.mul (RationalBall.point x) (ball (minus i j))))
def bound (x : ℚ) := detFour RationalBall.add RationalBall.mul RationalBall.neg (pencilBall x)
noncomputable def D (A B : Four ℝ) (x : ℝ) := (A - x • B).det

theorem bounds_real {A B : Four ℝ}
    (hA : ∀ i j, (ball (plus i j)).Contains (A i j))
    (hB : ∀ i j, (ball (minus i j)).Contains (B i j)) (x : ℚ) :
    (bound x).Contains (D A B x) := by
  apply detFour_contains
  intro i j
  simpa [pencilBall,sub_eq_add_neg] using RationalBall.contains_add (hA i j)
    (RationalBall.contains_neg (RationalBall.contains_mul (RationalBall.contains_point x) (hB i j)))


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem finite_bounds :
    (bound (-2000)).radius < (bound (-2000)).center ∧
    (bound (-1000)).center < -(bound (-1000)).radius ∧
    (bound (-1/50)).center < -(bound (-1/50)).radius ∧
    (bound (-1/100)).radius < (bound (-1/100)).center ∧
    (bound (3/100)).radius < (bound (3/100)).center ∧
    (bound (1/20)).center < -(bound (1/20)).radius := by decide +kernel

theorem signed_pencil {A B : Four ℝ}
    (hA : ∀ i j, (ball (plus i j)).Contains (A i j))
    (hB : ∀ i j, (ball (minus i j)).Contains (B i j)) :
    0 < D A B (-2000) ∧ D A B (-1000)<0 ∧ D A B (-1/50)<0 ∧
    0<D A B (-1/100) ∧ 0<D A B (3/100) ∧ D A B (1/20)<0 := by
  have pos (x : ℚ) (hx : (bound x).radius < (bound x).center) : 0<D A B x := by
    have hr := (abs_le.mp (bounds_real hA hB x)).1
    have := Rat.cast_lt (K:=ℝ) |>.mpr hx
    linarith
  have neg (x : ℚ) (hx : (bound x).center < -(bound x).radius) : D A B x<0 := by
    have hr := (abs_le.mp (bounds_real hA hB x)).2
    have hcast : ((bound x).center:ℝ) < -((bound x).radius:ℝ) := by exact_mod_cast hx
    linarith

  obtain ⟨a,b,c,d,e,f⟩ := finite_bounds
  have he : ((3/100:ℚ):ℝ) = 3/100 := by norm_num
  have hf : ((1/20:ℚ):ℝ) = 1/20 := by norm_num
  exact ⟨by simpa using pos _ a,by simpa using neg _ b,by exact_mod_cast neg _ c,
    by exact_mod_cast pos _ d,he ▸ pos _ e,hf ▸ neg _ f⟩

theorem three_real_multipliers {A B : Four ℝ}
    (hA : ∀ i j, (ball (plus i j)).Contains (A i j))
    (hB : ∀ i j, (ball (minus i j)).Contains (B i j)) :
    (∃ x ∈ Ioo (-2000:ℝ) (-1000), D A B x=0) ∧
    (∃ x ∈ Ioo (-1/50:ℝ) (-1/100), D A B x=0) ∧
    (∃ x ∈ Ioo (3/100:ℝ) (1/20), D A B x=0) := by
  obtain ⟨a,b,c,d,e,f⟩ := signed_pencil hA hB
  have hc : Continuous (D A B) := by
    unfold D
    fun_prop
  exact ⟨intermediate_value_Ioo' (by norm_num) hc.continuousOn ⟨b,a⟩,
    intermediate_value_Ioo (by norm_num) hc.continuousOn ⟨c,d⟩,
    intermediate_value_Ioo' (by norm_num) hc.continuousOn ⟨f,e⟩⟩

end SolitonClassification.Rotating.RationalRotationFiftyPencil

#print axioms SolitonClassification.Rotating.RationalRotationFiftyPencil.three_real_multipliers
