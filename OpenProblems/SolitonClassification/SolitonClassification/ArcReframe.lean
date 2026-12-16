import SolitonClassification.ArcDirections

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

/-- `hand` is the orientation of the plane, `way` the direction of traversal. -/
def hand (i : Direction) : ℝ := sign i.1
def way (i : Direction) : ℝ := sign (!i.2)

variable (i : Direction)

theorem hand_sq : hand i ^2=1 := by
  rcases i with ⟨j,k⟩
  cases j <;> norm_num [hand,sign]

theorem way_sq : way i ^2=1 := by
  rcases i with ⟨j,k⟩
  cases k <;> norm_num [way,sign]

theorem way_ne : way i≠0 := sign_ne _

theorem way_positive : 0<way i ↔ i.2=true := by
  rcases i with ⟨j,k⟩
  cases k <;> norm_num [way,sign]

theorem twice (x : ℝ) : way i*(way i*x)=x := by rw [←mul_assoc,←sq,way_sq,one_mul]

theorem twice_hand (x : ℝ) : hand i*(hand i*x)=x := by rw [←mul_assoc,←sq,hand_sq,one_mul]

theorem turn_back {f : ℝ → ℝ} {L : ℝ} (g : Function.Periodic f L) (s : ℝ) :
    f (way i*(s+L))=f (way i*s) := by
  rw [mul_add]
  rcases i with ⟨j,k⟩
  cases k
  · simp only [way,sign, Bool.not_false,↓reduceIte,neg_one_mul]
    exact g.neg _
  · simp only [way,sign,Bool.not_true,Bool.false_eq_true,↓reduceIte,one_mul]
    exact g _

theorem signed_rate {f : ℝ → ℝ} {u t : ℝ} (h : HasDerivAt f u (way i*t)) :
    HasDerivAt (fun s => f (way i*s)) (way i*u) t := by
  apply (h.comp (h:=fun s => way i*s) t ((hasDerivAt_id' t).const_mul _)).congr_deriv
  ring

def reframe (c : ClosedUnitFrenetCurve) : ClosedUnitFrenetCurve where
  period := c.period
  period_pos := c.period_pos
  x s := c.x (way i*s)
  y s := hand i*c.y (way i*s)
  tx s := way i*c.tx (way i*s)
  ty s := hand i*(way i*c.ty (way i*s))
  k s := hand i*(way i*c.k (way i*s))
  v s := hand i*c.v (way i*s)
  w s := hand i*(way i*c.w (way i*s))
  dx t := signed_rate i (c.dx _)
  dy t := (signed_rate i (c.dy _)).const_mul _
  dtx t := by
    apply ((signed_rate i (c.dtx _)).const_mul (way i)).congr_deriv
    ring_nf
    rw [hand_sq]
    ring
  dty t := by
    apply (((signed_rate i (c.dty _)).const_mul (way i)).const_mul (hand i)).congr_deriv
    ring
  dk t := by
    apply (((signed_rate i (c.dk _)).const_mul (way i)).const_mul (hand i)).congr_deriv
    rw [twice]
  dv t := (signed_rate i (c.dv _)).const_mul _
  continuous_w := by
    have h := c.continuous_w
    fun_prop
  unit t := by simp only [mul_pow,way_sq,hand_sq,one_mul,c.unit]
  periodic_x := turn_back i c.periodic_x
  periodic_y t := by simp only [turn_back i c.periodic_y]
  periodic_tx t := by simp only [turn_back i c.periodic_tx]
  periodic_ty t := by simp only [turn_back i c.periodic_ty]
  periodic_k t := by simp only [turn_back i c.periodic_k]
  periodic_v t := by simp only [turn_back i c.periodic_v]

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.reframe
#print axioms ClosedSimilarity.ShapeMoments.Shooting.twice
#print axioms ClosedSimilarity.ShapeMoments.Shooting.turn_back
