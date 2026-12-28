import PhaseHullFlow.AngleGuide

/-! # A weighted angular error and the comparison jump -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace MigrationGeometry.PhaseHulls

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
def co (x y θ : ℝ) := x*cos θ+y*sin θ
def si (x y θ : ℝ) := -x*sin θ+y*cos θ
def miss (x y θ : ℝ) := 1-co x y θ
def wt (d : ℝ) := 1+2*d^2
def dw (d : ℝ) := 4*d
def error (x y θ φ : ℝ) := wt (θ-φ)*miss x y θ
def rate (x y θ φ : ℝ) := dw (θ-φ)*miss x y θ - wt (θ-φ)*si x y θ

theorem circle (u : x^2+y^2=1) (θ : ℝ) : co x y θ^2+si x y θ^2=1 := by
  unfold co si
  linear_combination (sin θ^2+cos θ^2)*u+sin_sq_add_cos_sq θ

theorem unit_abs (u : x^2+y^2=1) : |x|≤1 ∧ |y|≤1 := by
  constructor <;> apply abs_le.mpr <;> constructor <;>
    nlinarith only [u,sq_nonneg x,sq_nonneg y,sq_nonneg (x-1),sq_nonneg (y-1),
      sq_nonneg (x+1),sq_nonneg (y+1)]

theorem bounds (u : x^2+y^2=1) (θ : ℝ) :
    0≤miss x y θ ∧ miss x y θ≤2 ∧ |si x y θ|≤1 ∧ si x y θ^2≤2*miss x y θ := by
  have z := circle u θ
  obtain ⟨j,k⟩ := unit_abs z
  unfold miss
  exact ⟨sub_nonneg.mpr ((le_abs_self _).trans j),
    by linarith only [(abs_le.mp j).1],k,by linarith only [z,sq_nonneg (1-co x y θ)]⟩

theorem deviation (u : x^2+y^2=1) (θ : ℝ) :
    (x-cos θ)^2+(y-sin θ)^2=2*miss x y θ := by
  unfold miss co
  linear_combination u+sin_sq_add_cos_sq θ

theorem wt_one (d : ℝ) : 1≤wt d := by unfold wt;linarith only [sq_nonneg d]

theorem weights (i : |d|≤1/100) : wt d≤2 ∧ |dw d|≤1/20 := by
  obtain ⟨a,b⟩ := abs_le.mp i
  unfold wt dw
  rw [abs_le]
  exact ⟨by nlinarith only [a,b],by constructor <;> linarith only [a,b]⟩
end Relative
end Angular

end

/-! ## Quadratic error for one rotation -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
theorem co_path (x y a b t : ℝ) :
    HasDerivAt (fun s => co x y (a+s*b)) (b*si x y (a+t*b)) t := by
  have e := ((hasDerivAt_id' t).mul_const b).const_add a
  exact ((e.cos.const_mul x).fun_add (e.sin.const_mul y)).congr_deriv (by unfold si;ring)

theorem si_path (x y a b t : ℝ) :
    HasDerivAt (fun s => b*si x y (a+s*b)) (-b^2*co x y (a+t*b)) t := by
  have e := ((hasDerivAt_id' t).mul_const b).const_add a
  exact (((e.sin.const_mul (-x)).fun_add (e.cos.const_mul y)).const_mul b).congr_deriv
    (by unfold co;ring)

theorem miss_jump (u : x^2+y^2=1) (a b : ℝ) :
    miss x y b-miss x y a≤-(b-a)*si x y b+(b-a)^2 ∧
      |miss x y a-miss x y b|≤|b-a| := by
  have e : a+1*(b-a)=b := by ring
  have s : a+0*(b-a)=a := by ring
  have h := backward_step (s:=0) (t:=1) zero_lt_one
    (fun t _ => co_path x y a (b-a) t) (fun t _ => si_path x y a (b-a) t)
    (K:=(b-a)^2) (by
      intro v _
      rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (sq_nonneg _) (unit_abs (circle u _)).1)
  rw [s,e,sub_zero,one_mul,one_pow,one_mul] at h
  unfold miss
  refine ⟨by linarith only [h],?_⟩
  obtain ⟨v,_,t⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun z _ => (co_path x y a (b-a) z).continuousAt.continuousWithinAt)
    (fun z _ => co_path x y a (b-a) z)
  rw [e,s,sub_zero,div_one] at t
  rw [sub_sub_sub_cancel_left,←t,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (unit_abs (circle u _)).2
end Relative
end Angular

end

/-! ## Update of the comparison angle at fixed tangent -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
theorem tilt (i : |θ-φ|≤1/100) : |dw (θ-φ)|≤1 := (weights i).2.trans (by norm_num)

theorem jump (a : x^2+y^2=1) (i : |θ-φ|≤1/100) (j : |φ-σ|≤δ) :
    error x y θ φ-error x y η σ ≤
      (θ-η)*rate x y θ φ+3*(θ-η)^2+δ*error x y η σ := by
  have b := (bounds a η).1
  have c := (tilt i)
  have u := (weights i).1
  obtain ⟨m,l⟩ := miss_jump a η θ
  have d : wt (θ-φ)-wt (η-σ) ≤ dw (θ-φ)*(θ-η)+δ := by
    have z : dw (θ-φ)*(σ-φ)≤δ := by
      apply (le_abs_self _).trans
      rw [abs_mul,abs_sub_comm σ]
      exact (mul_le_of_le_one_left (abs_nonneg _) c).trans j
    unfold wt dw at *
    linarith only [z,sq_nonneg ((θ-φ)-(η-σ))]
  have r : dw (θ-φ)*(θ-η)*(miss x y η-miss x y θ) ≤ (θ-η)^2 := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,←sq_abs,sq]
    exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) c) l (abs_nonneg _) (abs_nonneg _)
  have w := (zero_le_one.trans (wt_one (θ-φ)))
  unfold error rate
  linarith only [mul_le_mul_of_nonneg_left m w,mul_le_mul_of_nonneg_right d b,
    mul_le_mul_of_nonneg_right u (sq_nonneg (θ-η)),r,
    mul_le_mul_of_nonneg_right (wt_one (η-σ)) (mul_nonneg ((abs_nonneg _).trans j) b)]
end Relative
end Angular

end

/-! ## The angular forcing is Lipschitz in the physical tangent -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
def lin (r x y θ φ : ℝ) := dw (θ-φ)*(r-co x y θ) - wt (θ-φ)*si x y θ

theorem lin_rate (x y θ φ r : ℝ) : lin r (r*x) (r*y) θ φ=r*rate x y θ φ := by
  unfold lin rate miss co si;ring

theorem lin_sq (i : |θ-φ|≤1/100) (j : (r-s)^2≤(x-a)^2+(y-b)^2) :
    (lin r x y θ φ-lin s a b θ φ)^2≤25*((x-a)^2+(y-b)^2) := by
  let X := x-a
  let Y := y-b
  let T := (r-s)-co X Y θ
  have z : co X Y θ^2+si X Y θ^2=X^2+Y^2 := by
    unfold co si
    linear_combination (X^2+Y^2)*sin_sq_add_cos_sq θ
  have u : dw (θ-φ)^2≤1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (tilt i) 2
  have w : wt (θ-φ)^2≤4 := by
    exact (pow_le_pow_left₀ (zero_le_one.trans (wt_one _)) (weights i).1 2).trans_eq (by norm_num)
  have m : lin r x y θ φ-lin s a b θ φ=dw (θ-φ)*T-wt (θ-φ)*si X Y θ := by
    unfold lin T X Y co si;ring
  have g : T^2≤2*((r-s)^2+co X Y θ^2) := by
    unfold T;linarith only [sq_nonneg (r-s+co X Y θ)]
  rw [m]
  change (r-s)^2≤X^2+Y^2 at j
  change _≤25*(X^2+Y^2)
  linarith only [g,j,z,sq_nonneg (si X Y θ),sq_nonneg (co X Y θ),
    sq_nonneg (dw (θ-φ)*T+wt (θ-φ)*si X Y θ),
    mul_le_mul_of_nonneg_right w (sq_nonneg (si X Y θ)),
    mul_le_mul_of_nonneg_right u (sq_nonneg T)]

theorem rad_sq (i : 0≤r) (j : 0≤s) (l : x^2+y^2=1) (u : a^2+b^2=1) :
    (r-s)^2≤(r*x-s*a)^2+(r*y-s*b)^2 := by
  have h : 0≤1-x*a-y*b := by linarith only [l,u,sq_nonneg (x-a),sq_nonneg (y-b)]
  linarith only [mul_nonneg (mul_nonneg i j) h,
    congrArg (fun z => r^2*z) l,congrArg (fun z => s^2*z) u]
end Relative
end Angular

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.bounds
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.deviation
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.miss_jump
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.jump
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.lin_sq
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.rad_sq
