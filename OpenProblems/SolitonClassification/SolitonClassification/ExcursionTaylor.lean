import SolitonClassification.ExcursionWindow

noncomputable section
open MeasureTheory Set
namespace ClosedSimilarity.ExcursionWindow

private theorem increment_nonneg {f g : ℝ → ℝ} {a b : ℝ}
    (ab : a ≤ b) (df : ∀t, HasDerivAt f (g t) t)
    (pos : ∀t∈Icc a b, 0 ≤ g t) : f a ≤ f b := by
  have mono : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t _=>(df t).continuousAt.continuousWithinAt)
      (fun t _=>(df t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(df t).deriv]
    exact pos t (interior_subset ht)
  exact mono (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab

/-- Both endpoint Taylor estimates. A single nonnegative integral controls the
nonuniform part of the acceleration on every subinterval. -/
theorem taylor_both {X D J q : ℝ → ℝ} {a b B C z : ℝ} (ab : a ≤ b)
    (dX : ∀t, HasDerivAt X (D t) t) (dD : ∀t, HasDerivAt D (J t) t)
    (cj : Continuous J) (cq : Continuous q) (qn : ∀t, 0 ≤ q t)
    (cn : 0 ≤ C) (acc : ∀t∈Icc a b, J t ≤ B+C*q t)
    (charge : (∫t in a..b,q t) ≤ z) :
    X b-X a-(b-a)*D a ≤ B*(b-a)^2/2+C*z*(b-a) ∧
    X a-X b+(b-a)*D b ≤ B*(b-a)^2/2+C*z*(b-a) := by
  have inc (u v : ℝ) (ua : a≤u) (uv : u≤v) (vb : v≤b) :
      D v-D u ≤ B*(v-u)+C*z := by
    have h:=intervalIntegral.integral_mono_on (μ:=volume) uv (cj.intervalIntegrable u v)
      ((continuous_const.add (cq.const_mul C)).intervalIntegrable u v)
      (fun t ht=>acc t ⟨ua.trans ht.1,ht.2.trans vb⟩)
    change (∫ t in u..v, J t) ≤ ∫ t in u..v, B+C*q t at h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>dD t) (cj.intervalIntegrable u v),
      intervalIntegral.integral_add (continuous_const.intervalIntegrable ..) ((cq.const_mul C).intervalIntegrable ..),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,smul_eq_mul] at h
    have sub := intervalIntegral.integral_mono_interval (μ:=volume) ua uv vb
      (Filter.Eventually.of_forall qn) (cq.intervalIntegrable a b)
    linarith only [h,mul_le_mul_of_nonneg_left (sub.trans charge) cn]
  let l := fun t => B*(t-a)^2/2+(C*z+D a)*(t-a)-X t
  have dl (t : ℝ) : HasDerivAt l (B*(t-a)+C*z+D a-D t) t := by
    apply ((((((hasDerivAt_id t).sub_const a).pow 2).const_mul B).div_const 2).add
      (((hasDerivAt_id t).sub_const a).const_mul (C*z+D a))).sub (dX t) |>.congr_deriv
    simp only [id_eq]; ring
  have left := increment_nonneg ab dl (fun t ht => by linarith only [inc a t le_rfl ht.1 ht.2])
  let r := fun t => X t-B*(b-t)^2/2-(D b-C*z)*t
  have dr (t : ℝ) : HasDerivAt r (D t+B*(b-t)-D b+C*z) t := by
    have h1 := ((((hasDerivAt_id t).const_sub b).pow 2).const_mul B).div_const 2
    have h2 := ((dX t).sub h1).sub ((hasDerivAt_id t).const_mul (D b-C*z))
    apply h2.congr_deriv
    simp only [id_eq]; ring
  have right := increment_nonneg ab dr (fun t ht => by linarith only [inc t b ht.1 ht.2 le_rfl])
  dsimp [l] at left
  dsimp [r] at right
  constructor <;> linarith

end ClosedSimilarity.ExcursionWindow
#print axioms ClosedSimilarity.ExcursionWindow.taylor_both
