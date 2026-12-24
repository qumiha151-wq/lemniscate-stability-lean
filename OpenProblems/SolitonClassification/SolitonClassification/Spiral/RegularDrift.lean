import SolitonClassification.Spiral.RotatingProjections

/-! # A regular mean drift and bounds from compactness -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
open FrozenStress (psi chi remJ)
namespace Frame
variable {z : Vector4} {w : ℝ → Vector4} {s t a b : ℝ}

variable {M C : ℝ}

abbrev Pack := Fin 6 → ℝ

def pack (a b : ℝ) (z : Vector4) : Pack :=
  ![shape z,slope z,along z,across z,b,a*mag z]

def poly (v : Pack) : Vector4 :=
  let u := v 0
  let j := v 1
  let x := v 2
  let y := v 3
  let p := j*x+u^2/2*y
  let f := longitudinal u j (v 4)
  let g := lateral u j (v 4)
  ![-psi u j x y+v 5*u,chi u j x y,remJ u j x y p+v 5*noise u j x y f g p,
    gainError u j x y p-v 5*dChi u j x y f g]

def cost (a b : ℝ) (z : Vector4) := poly (pack a b z)

theorem poly_c : Continuous poly := by
  apply continuous_pi
  intro i
  fin_cases i <;>
    simp [poly,psi,chi,remJ,noise,gainError,meanGain,dChi,dPsi,longitudinal,lateral] <;>
    fun_prop

structure Band (M a b : ℝ) (z : Vector4) : Prop where
  pos : 0<mag z
  pitch : |b|≤1
  sq : lengthSq z ≤ M^2
  stress : |a*mag z|≤M

structure Budget (M C : ℝ) : Prop where
  size : 2≤M
  pos : 0<C
  bound : ∀ {a b z}, Band M a b z → ∀ i : Fin 4, |cost a b z i| ≤ C

theorem Band.pack_bound (h : Band M a b z) (m : 2≤M) : ‖pack a b z‖≤M := by
  have u : 0<M := by linarith
  have o := osc h.pos
  have d : |shape z^2/2|≤1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs]
    linarith only [o,sq_nonneg (slope z)]
  have j := (norm_sq h.pos).le.trans h.sq
  rw [pi_norm_le_iff_of_nonneg u.le]
  intro i
  fin_cases i <;> simp only [Real.norm_eq_abs]
  · change |shape z|≤M
    apply le_of_sq_le_sq _ u.le
    rw [sq_abs]
    linarith only [(abs_le.mp d).2,pow_le_pow_left₀ (by norm_num) m 2]
  · change |slope z|≤M
    apply le_of_sq_le_sq _ u.le
    rw [sq_abs]
    linarith only [o,sq_nonneg (shape z^2/2),pow_le_pow_left₀ (by norm_num) m 2]
  · change |along z|≤M
    apply le_of_sq_le_sq _ u.le
    rw [sq_abs]
    linarith only [j,sq_nonneg (across z)]
  · change |across z|≤M
    apply le_of_sq_le_sq _ u.le
    rw [sq_abs]
    linarith only [j,sq_nonneg (along z)]
  · exact h.pitch.trans (by linarith only [m])
  · exact h.stress

theorem budgets (m : 2≤M) : ∃ C : ℝ, Budget M C := by
  obtain ⟨C,h⟩ := (isCompact_closedBall (0:Pack) M).exists_bound_of_continuousOn
    poly_c.continuousOn
  refine ⟨max 1 C,m,lt_max_of_lt_left zero_lt_one,?_⟩
  intro a b z k i
  have e := h (pack a b z) (by simpa using k.pack_bound m)
  exact (Real.norm_eq_abs _).symm.le.trans
    ((norm_le_pi_norm (cost a b z) i).trans (e.trans (le_max_right _ _)))

end Frame

end

/-! ## Derivative identities with the regular drift and inverse-power errors -/

section
open FrozenStress (psi chi remJ)
namespace Frame
variable {z : Vector4} {w : ℝ → Vector4} {s t a b : ℝ}

variable {M C : ℝ}

def Jc (a : ℝ) (z : Vector4) :=
  impact z-psi (shape z) (slope z) (along z) (across z)/root z^2+a*shape z
def Hc (z : Vector4) :=
  -(root z^2*along z)-chi (shape z) (slope z) (along z) (across z)/root z

theorem Jc_eq (a b : ℝ) (p : 0<mag z) :
    Jc a z - impact z = cost a b z 0/mag z := by
  change _ = (-psi (shape z) (slope z) (along z) (across z)+a*mag z*shape z)/mag z
  rw [Jc,root_sq]
  field_simp
  ring

theorem Hc_eq (a b : ℝ) (p : 0<mag z) :
    Hc z - drop z = -(cost a b z 1/root z) := by
  rw [Hc,drop,root_sq,rad_eq p]
  change _ = -(chi (shape z) (slope z) (along z) (across z)/root z)
  ring

theorem dJc (e : Solves (driven a (a*b)) w) (p : 0<mag (w s)) :
    HasDerivAt (fun t => Jc a (w t))
      (a*b*drift (w s) + cost a b (w s) 2/mag (w s)^2) s := by
  apply (moving e p).offset.congr_deriv
  let u := shape (w s)
  let v := slope (w s)
  let x := along (w s)
  let y := across (w s)
  let j := v*x+u^2/2*y
  change _ = a*b*drift (w s) + (remJ u v x y j +
    a*mag (w s)*noise u v x y (longitudinal u v b) (lateral u v b) j)/mag (w s)^2
  unfold drift
  dsimp [u,v,x,y,j]
  rw [←root_sq]
  field_simp [positive p]
  ring

theorem dHc (e : Solves (driven a (a*b)) w) (p : 0<mag (w s)) :
    HasDerivAt (fun t => Hc (w t))
      (meanGain (along (w s)) (across (w s)) -
        a*mag (w s)*longitudinal (shape (w s)) (slope (w s)) b +
        cost a b (w s) 3/root (w s)^3) s := by
  apply (moving e p).growth.congr_deriv
  let u := shape (w s)
  let v := slope (w s)
  let x := along (w s)
  let y := across (w s)
  change _ = _ - _ + (gainError u v x y (v*x+u^2/2*y) -
    a*mag (w s)*dChi u v x y (longitudinal u v b) (lateral u v b))/root (w s)^3
  dsimp [u,v,x,y]
  rw [←root_sq]
  have lin (U V X Y f g : ℝ) :
      dChi U V X Y (a*f) (a*g) = a*dChi U V X Y f g := by unfold dChi; ring
  rw [lin,sub_div]
  have h := positive p
  field_simp
  ring

end Frame

end

/-! ## Bounds on both correctors and their accumulated error rates -/

section
open FrozenStress (psi chi remJ)
namespace Frame
variable {z : Vector4} {w : ℝ → Vector4} {s t a b : ℝ}

variable {M C : ℝ}

theorem longitudinal_bound (p : 0<mag z) (g : |b|≤1) :
    |longitudinal (shape z) (slope z) b|≤2 := by
  have j := osc p
  have v : |slope z| ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs]
    linarith only [j,sq_nonneg (shape z^2/2)]
  have u : |shape z^2/2|≤1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs]
    linarith only [j,sq_nonneg (slope z)]
  unfold longitudinal
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  linarith only [u,mul_le_mul g v (abs_nonneg _) zero_le_one]

theorem Band.project (g : Band M a b z) (m : 0≤M) : drop z ≤ M*mag z := by
  apply le_of_sq_le_sq _ (mul_nonneg m (mag0 z))
  rw [drop,neg_sq,mul_pow]
  linarith only [frame_sq z,mul_le_mul_of_nonneg_left g.sq (sq_nonneg (mag z)),sq_nonneg (side z)]

namespace Budget
variable (h : Budget M C)
include h

theorem jumpJ (g : Band M a b z) : |Jc a z-impact z| ≤ C/mag z := by
  rw [Jc_eq a b g.pos,abs_div,abs_of_pos g.pos]
  exact div_le_div_of_nonneg_right (h.bound g 0) g.pos.le

theorem jumpH (g : Band M a b z) (r : 1≤mag z) : |Hc z-drop z| ≤ C := by
  have j : 1≤root z := by nlinarith only [positive g.pos,root_sq z,r]
  rw [Hc_eq a b g.pos,abs_neg,abs_div,abs_of_pos (positive g.pos)]
  exact (div_le_self (abs_nonneg _) j).trans (h.bound g 1)

theorem J_rate (e : Solves (driven a (a*b)) w) (g : Band M a b (w s)) :
    ∃ d, HasDerivAt (fun t => Jc a (w t)) d s ∧
      |d-a*b*drift (w s)| ≤ C/mag (w s)^2 := by
  refine ⟨_,dJc e g.pos,?_⟩
  rw [add_sub_cancel_left,abs_div,abs_of_nonneg (sq_nonneg (mag (w s)))]
  exact div_le_div_of_nonneg_right (h.bound g 2) (sq_nonneg _)

end Budget
end Frame

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.Frame.budgets
#print axioms ClosedSimilarity.Limits.Spiral.Frame.dJc
#print axioms ClosedSimilarity.Limits.Spiral.Frame.dHc
#print axioms ClosedSimilarity.Limits.Spiral.Frame.Budget.jumpH
#print axioms ClosedSimilarity.Limits.Spiral.Frame.Budget.J_rate
