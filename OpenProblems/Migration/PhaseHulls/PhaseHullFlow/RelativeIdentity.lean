import PhaseHullFlow.RelativeAngle

/-! # Relative angular dissipation under coefficient perturbation -/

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
def diff (m n Q : ℝ) := m^2+n^2-2*m*n*(1-Q)
def diss (m n Q : ℝ) := diff m n Q+Q*n^2
def core (m n Q S d : ℝ) :=
  -wt d*diff m n Q+(wt d-4)*Q*n^2-2*dw d*n*(S*(m-n))

theorem diff_pos (a : (1-q₀)^2+v^2=1) (m n : ℝ) :
    0≤diff m n q₀ := by
  unfold diff
  linarith only [sq_nonneg (m-n*(1-q₀)),sq_nonneg (n*v),
    congrArg (fun t => n^2*t) a]

theorem mix_sq (a : (1-q₀)^2+v^2=1) (m n : ℝ) :
    (v*(m-n))^2≤2*q₀*diff m n q₀ := by
  unfold diff
  linarith only [sq_nonneg (q₀*(m+n)),congrArg (fun t => (m-n)^2*t) a]

theorem mixed_product (a : (1-q₀)^2+v^2=1) (i : 0≤q₀) (m n : ℝ) :
    |n*(v*(m-n))|≤diss m n q₀ := by
  have u := mix_sq a m n
  have j := diff_pos a m n
  have w := mul_nonneg i (sq_nonneg n)
  rw [←sq_le_sq₀ (abs_nonneg _) (show 0≤diss m n q₀ from add_nonneg j w),sq_abs]
  unfold diss
  linarith only [mul_le_mul_of_nonneg_left u (sq_nonneg n),
    sq_nonneg (diff m n q₀),sq_nonneg (q₀*n^2)]

theorem bulk (a : (1-q₀)^2+v^2=1) (i : 0≤q₀) (h : |d|≤1/100) (m n : ℝ) :
    core m n q₀ v d ≤ -(3/4)*diss m n q₀ := by
  obtain ⟨y,w⟩ := weights h
  have k := mixed_product a i m n
  have r : -(dw d*(n*(v*(m-n))))≤1/20*diss m n q₀ := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_mul w k (abs_nonneg _) (by norm_num)
  have l := diff_pos a m n
  have b := mul_nonneg i (sq_nonneg n)
  unfold core diss
  unfold diss at r
  linarith only [r,l,b,mul_le_mul_of_nonneg_right (wt_one d) l,
    mul_le_mul_of_nonneg_right y b]
end Relative
end Angular

end

/-! ## The relative identity for the common part of the diffusion -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
def grad (x e d : ℝ) := wt d*(x-e)
def slope (x j e l d m n p : ℝ) := dw d*(n-p)*(x-e)+wt d*(m*j-n*l)
def current (r s x j m : ℝ) := r*m*j-s*x
def drive (r s Q S d m n p : ℝ) :=
  s*(dw d*Q-wt d*S)+r*(4*(n-p)*Q+dw d*S*(m-n)-dw d*(n-p)*S-wt d*(1-Q)*(m-n))
def rem (r s Q S d m n p : ℝ) :=
  r*core m n Q S d+r*p*(dw d*(S*(m-n))+4*Q*n)-s*dw d*p*Q

theorem relative_identity (a : x^2+y^2=1) (θ d m n p r s : ℝ) :
    -(current r s x (-y) m*slope x (-y) (cos θ) (-sin θ) d m n p+
       current r s y x m*slope y x (sin θ) (cos θ) d m n p)
       -n*drive r s (miss x y θ) (si x y θ) d m n p =
      rem r s (miss x y θ) (si x y θ) d m n p := by
  unfold rem core diff drive slope current miss co si
  linear_combination (s*dw d*(n-p)-r*wt d*m^2)*a

theorem slope_sq (a : x^2+y^2=1) (h : |d|≤1/100) (θ m n p : ℝ) :
    slope x (-y) (cos θ) (-sin θ) d m n p^2+slope y x (sin θ) (cos θ) d m n p^2 ≤
      8*diss m n (miss x y θ)+8*p^2*miss x y θ := by
  have l := (bounds a θ).1
  have c : dw d^2≤1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) ((weights h).2.trans (by norm_num : (1:ℝ)/20≤1)) 2
  have w := pow_le_pow_left₀ (zero_le_one.trans (wt_one d)) (weights h).1 2
  have g : (m*(-y)-n*(-sin θ))^2+(m*x-n*cos θ)^2=diff m n (miss x y θ) := by
    unfold diff miss co
    linear_combination m^2*a+n^2*sin_sq_add_cos_sq θ
  have u (b e j k : ℝ) : slope b j e k d m n p^2≤
      2*(n-p)^2*(b-e)^2+8*(m*j-n*k)^2 := by
    unfold slope
    linarith only [sq_nonneg (dw d*(n-p)*(b-e)-wt d*(m*j-n*k)),
      mul_le_mul_of_nonneg_right c (sq_nonneg ((n-p)*(b-e))),
      mul_le_mul_of_nonneg_right w (sq_nonneg (m*j-n*k))]
  unfold diss
  linarith only [g,u x (cos θ) (-y) (-sin θ),u y (sin θ) x (cos θ),
    congrArg (fun t => (n-p)^2*t) (deviation a θ),mul_nonneg l (sq_nonneg (n+p))]
end Relative
end Angular

end

/-! ## Costs of the spatially varying reference -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
theorem circ_aux (a : x^2+y^2=1) (θ : ℝ) :
    (1-miss x y θ)^2+si x y θ^2=1 := by
  rw [miss,sub_sub_cancel];exact circle a θ

theorem diss_nn (a : x^2+y^2=1) (θ m n : ℝ) : 0≤diss m n (miss x y θ) :=
  add_nonneg (diff_pos (circ_aux a θ) _ _) (mul_nonneg (bounds a θ).1 (sq_nonneg _))

theorem tilt_abs (h : |d|≤1/100) : |dw d|≤1 := (weights h).2.trans (by norm_num)

theorem moving_cost (a : (1-q₀)^2+v^2=1) (i : 0≤q₀) (h : |d|≤1/100) (m n p : ℝ) :
    p*(dw d*(v*(m-n))+4*q₀*n)≤diss m n q₀/4+36*p^2*q₀ := by
  let B := dw d*(v*(m-n))+4*q₀*n
  have w : dw d^2≤1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (tilt_abs h) 2
  have j := diff_pos a m n
  have z : B^2≤36*q₀*diss m n q₀ := by
    unfold B diss
    linarith only [mix_sq a m n,sq_nonneg (4*q₀*n-dw d*(v*(m-n))),
      mul_le_mul_of_nonneg_right w (sq_nonneg (v*(m-n))),mul_nonneg i j,sq_nonneg (q₀*n)]
  have r : 0≤diss m n q₀ := add_nonneg j (mul_nonneg i (sq_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  change (p*B)^2≤_
  linarith only [mul_le_mul_of_nonneg_left z (sq_nonneg p),
    sq_nonneg (diss m n q₀/4-36*p^2*q₀)]

theorem common_cost (a : (1-q₀)^2+v^2=1) (i : 0≤q₀) (h : |d|≤1/100)
    (m n s : ℝ) {p : ℝ} (l : 0<r) (u : 0<b) (k : κ≤b*r) (t : b*r≤R)
    (w : b≤R) (j : |p|≤R) :
    b*rem r s q₀ v d m n p ≤ -κ/2*diss m n q₀ + 36*R^3*q₀ + R^2*|s| *q₀ := by
  have c := u.trans_le w
  have e : 0≤diss m n q₀ := add_nonneg (diff_pos a m n) (mul_nonneg i (sq_nonneg _))
  have f : b*r*p^2≤R^3 := by
    have z := pow_le_pow_left₀ (abs_nonneg _) j 2
    rw [sq_abs] at z
    rw [show R^3=R*R^2 by ring]
    exact mul_le_mul t z (sq_nonneg _) c.le
  have y : -(b*s*dw d*p) ≤ R^2*|s| := by
    apply (neg_le_abs _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos u,show R^2*|s|=R*|s| *R by ring]
    apply mul_le_mul _ j (abs_nonneg _) (by positivity)
    exact (mul_le_of_le_one_right (by positivity) (tilt_abs h)).trans
      (mul_le_mul_of_nonneg_right w (abs_nonneg _))
  unfold rem
  have o := (mul_pos u l).le
  linarith only [mul_le_mul_of_nonneg_left (bulk a i h m n) o,
    mul_le_mul_of_nonneg_left (moving_cost a i h m n p) o,
    mul_le_mul_of_nonneg_right k e,mul_le_mul_of_nonneg_right f i,
    mul_le_mul_of_nonneg_right y i]
end Relative
end Angular

end

/-! ## The physical and frozen diffusion coefficients may differ -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

variable {z z₁ z₂ : Slice P} {m₀ n₀ w₀ q₀ r₀ u₀ v₀ a₀ b₀ d₀ θ φ η σ ρ al₁ μ₀ κ : ℝ}
namespace Relative
theorem young_mismatch (i : 0<κ) (x y : ℝ) :
    x*y ≤ κ/32*y^2+(8/κ)*x^2 := by
  apply le_of_mul_le_mul_left _ i
  rw [mul_add,←mul_assoc κ (8/κ),mul_div_cancel₀ _ i.ne']
  linarith only [sq_nonneg (κ*y-16*x)]

theorem mismatch (α₁ α₂ t₁ t₂ a b : ℝ) (i : 0<κ) :
    -a*(α₁*t₁+α₂*t₂) ≤ -b*(α₁*t₁+α₂*t₂) + κ/32*(t₁^2+t₂^2)
      + (8/κ)*(a-b)^2*(α₁^2+α₂^2) := by
  linarith only [young_mismatch i ((b-a)*α₁) t₁,young_mismatch i ((b-a)*α₂) t₂]

def factorQ (R κ : ℝ) := 36*R^3+κ/4*R^2
def fuel (r s m : ℝ) := s^2+(r*m)^2

theorem fuel_formula (a : x^2+y^2=1) (r s m : ℝ) :
    current r s x (-y) m^2+current r s y x m^2=fuel r s m := by
  unfold current fuel
  linear_combination (s^2+(r*m)^2)*a

theorem compare (z : x^2+y^2=1) (h : |d|≤1/100) (θ m n s a : ℝ) {p : ℝ}
    (l : 0<r) (u : 0<b) (i : 0<κ) (k : κ≤b*r) (t : b*r≤R) (w : b≤R) (j : |p|≤R) :
    -a*(current r s x (-y) m*slope x (-y) (cos θ) (-sin θ) d m n p+
       current r s y x m*slope y x (sin θ) (cos θ) d m n p)
       -b*n*drive r s (miss x y θ) (si x y θ) d m n p ≤
      -κ/4*diss m n (miss x y θ)+factorQ R κ*miss x y θ+
        R^2*|s| *miss x y θ + (8/κ)*(a-b)^2*fuel r s m := by
  have g := (bounds z θ).1
  have v := mismatch (current r s x (-y) m) (current r s y x m)
    (slope x (-y) (cos θ) (-sin θ) d m n p) (slope y x (sin θ) (cos θ) d m n p) a b i
  rw [fuel_formula z] at v
  have e := relative_identity z θ d m n p r s
  have c := common_cost (circ_aux z θ) g h m n s l u k t w j
  rw [←e] at c
  have y := pow_le_pow_left₀ (abs_nonneg _) j 2
  rw [sq_abs] at y
  unfold factorQ
  linarith only [v,c,mul_le_mul_of_nonneg_left (slope_sq z h θ m n p) i.le,
    mul_le_mul_of_nonneg_right y (mul_nonneg i.le g)]
end Relative
end Angular

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.mix_sq
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.bulk
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.relative_identity
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.slope_sq
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.moving_cost
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.common_cost
#print axioms MigrationGeometry.PhaseHulls.Angular.Relative.compare
