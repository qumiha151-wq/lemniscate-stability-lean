import PhaseHullFlow.ProjectionTests

/-! # Regularized one-dimensional variation for a support level -/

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

def ramp (k x : ℝ) := max (x-k) 0
def weight (k x : ℝ) := ramp k x ^ 2
def co (k x : ℝ) := 2*ramp k x

theorem ramp_zero (h : x≤k) : ramp k x=0 := max_eq_right (sub_nonpos.mpr h)
theorem ramp_active (h : k≤x) : ramp k x=x-k := max_eq_left (sub_nonneg.mpr h)
theorem ramp_ge (k x : ℝ) : 0≤ramp k x := le_max_right _ _

theorem ramp_dist (k x y : ℝ) : |ramp k x-ramp k y|≤|x-y| := by
  rcases le_total x k with j|j <;> rcases le_total y k with l|l
  · rw [ramp_zero j,ramp_zero l,sub_self,abs_zero];exact abs_nonneg _
  · rw [ramp_zero j,ramp_active l,abs_le];constructor <;>
      linarith [le_abs_self (x-y),neg_le_abs (x-y)]
  · rw [ramp_active j,ramp_zero l,abs_le];constructor <;>
      linarith [le_abs_self (x-y),neg_le_abs (x-y)]
  rw [ramp_active j,ramp_active l,sub_sub_sub_cancel_right]

theorem ramp_ac (k : ℝ) (h : AbsolutelyContinuousOnInterval f 0 P) :
    AbsolutelyContinuousOnInterval (fun x => ramp k (f x)) 0 P := by
  apply ac_of_control h
  intro s t
  rw [Real.dist_eq,Real.dist_eq]
  linarith only [ramp_dist k (f s) (f t),abs_nonneg (f s-f t)]

theorem weight_slope (k x : ℝ) : HasDerivAt (weight k) (co k x) x := by
  rcases lt_trichotomy x k with j|e|j
  · rw [co,ramp_zero j.le,mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds j] with y h
    simp only [weight,ramp_zero (le_of_lt h),ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
  · subst x
    rw [co,ramp_zero le_rfl,mul_zero,hasDerivAt_iff_tendsto_slope_left_right]
    constructor
    · apply (tendsto_const_nhds (x:=(0:ℝ))).congr'
      filter_upwards [self_mem_nhdsWithin] with y h
      simp [slope_def_field,weight,ramp_zero (le_of_lt h),ramp_zero le_rfl]
    have v : Tendsto (fun y : ℝ => y-k) (𝓝[>] k) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s:=Ioi k) (tendsto_id.sub_const k) : Tendsto (fun y : ℝ => y-k) _ (𝓝 (k-k)))
    apply v.congr'
    filter_upwards [self_mem_nhdsWithin] with y h
    simp only [slope_def_field,weight,ramp_active (le_of_lt h),ramp_zero le_rfl]
    field_simp [sub_ne_zero.mpr (ne_of_gt (show k<y from h))]
    ring
  rw [co,ramp_active j.le]
  have w := ((hasDerivAt_id' x).sub_const k).fun_pow 2
  norm_num at w
  apply w.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds j] with y h
  rw [weight,ramp_active (le_of_lt h)]

end

/-! ## A smooth regularization of the absolute slope -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

theorem weight_support (k x y : ℝ) :
    co k x*(y-x)≤weight k y-weight k x := by
  have a : ramp k x*(x-k)=ramp k x^2 := by
    rcases le_total x k with j|j
    · simp [ramp_zero j]
    rw [ramp_active j,sq]
  have z := mul_le_mul_of_nonneg_left (show y-k≤ramp k y from le_max_left _ _) (ramp_ge k x)
  unfold co weight
  linarith only [a,z,sq_nonneg (ramp k x-ramp k y)]

theorem ramp_bound (h : |x|≤M) : ramp k x≤M+|k| := by
  apply max_le
  · linarith only [le_abs_self x,h,neg_le_abs k]
  exact add_nonneg ((abs_nonneg _).trans h) (abs_nonneg _)

theorem weight_bound (h : |x|≤M) : weight k x≤(M+|k|)^2 :=
  pow_le_pow_left₀ (ramp_ge _ _) (ramp_bound h) _

theorem weight_diff (h : |x|≤M) (j : |y|≤M) :
    |weight k x-weight k y|≤2*(M+|k|)*|x-y| := by
  unfold weight
  rw [sq_sub_sq,abs_mul]
  have a := ramp_ge k x
  have b := ramp_ge k y
  rw [abs_of_nonneg (add_nonneg a b)]
  exact mul_le_mul (by linarith only [ramp_bound (k:=k) h,ramp_bound (k:=k) j])
    (ramp_dist k x y) (abs_nonneg _) (by linarith [abs_nonneg k,abs_nonneg x])

def round (ε x : ℝ) := √(ε^2+x^2)
def step (ε x : ℝ) := x/round ε x
def curv (ε x : ℝ) := ε^2/round ε x^3

theorem round_sq (ε x : ℝ) : round ε x^2=ε^2+x^2 := Real.sq_sqrt (by positivity)

theorem round_min (ε x : ℝ) : |x|≤round ε x ∧ ε≤round ε x := by
  have z : 0≤round ε x := Real.sqrt_nonneg _
  constructor
  · nlinarith only [z,round_sq ε x,sq_abs x,sq_nonneg ε,abs_nonneg x]
  nlinarith only [z,round_sq ε x,sq_nonneg x,sq_nonneg (ε-round ε x)]

theorem round_pos (h : 0<ε) (x : ℝ) : 0<round ε x := h.trans_le (round_min _ _).2

theorem round_upper (h : 0<ε) (x : ℝ) : round ε x≤ε+|x| := by
  nlinarith only [h,abs_nonneg x,sq_abs x,round_pos h x,round_sq ε x,mul_nonneg h.le (abs_nonneg x)]

theorem step_abs (h : 0<ε) (x : ℝ) : |step ε x|≤1 := by
  rw [step,abs_div,abs_of_pos (round_pos h _)]
  exact (div_le_one (round_pos h x)).mpr (round_min _ _).1

end

/-! ## Derivatives and scale-independent bounds for the regularization -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

theorem round_support (h : 0<ε) (x y : ℝ) :
    step ε x*(y-x)≤round ε y-round ε x := by
  have u : (ε^2+x*y)^2 ≤ (round ε x*round ε y)^2 := by
    rw [mul_pow,round_sq,round_sq]
    linarith only [sq_nonneg (ε*(x-y))]
  have v : ε^2+x*y≤round ε x*round ε y :=
    le_of_sq_le_sq u (mul_pos (round_pos h _) (round_pos h _)).le
  rw [step,div_mul_eq_mul_div,div_le_iff₀ (round_pos h _)]
  linarith only [v,round_sq ε x]

theorem round_dist (h : 0<ε) (x y : ℝ) :
    |round ε x-round ε y|≤|x-y| := by
  have e (x y : ℝ) : round ε x-round ε y≤|x-y| := by
    have w := mul_le_mul_of_nonneg_right (step_abs h x) (abs_nonneg (x-y))
    rw [←abs_mul,one_mul] at w
    linarith only [round_support h x y,(le_abs_self _).trans w]
  rw [abs_sub_le_iff]
  exact ⟨e x y,(e y x).trans_eq (abs_sub_comm _ _)⟩

theorem round_ac (h : 0<ε) (i : AbsolutelyContinuousOnInterval f 0 P) :
    AbsolutelyContinuousOnInterval (fun x => round ε (f x)) 0 P := by
  apply ac_of_control i
  intro s t
  rw [Real.dist_eq,Real.dist_eq]
  linarith only [round_dist h (f s) (f t),abs_nonneg (f s-f t)]

theorem step_ac (h : 0<ε) (i : AbsolutelyContinuousOnInterval f 0 P) :
    AbsolutelyContinuousOnInterval (fun x => step ε (f x)) 0 P := by
  simp only [step,div_eq_mul_inv]
  exact i.fun_mul (inverse_ac (round_ac h i) h (fun _ _ => (round_min _ _).2))

theorem round_deriv (h : 0<ε) (x : ℝ) : HasDerivAt (round ε) (step ε x) x := by
  have l := (((hasDerivAt_id' x).fun_pow 2).const_add (ε^2)).sqrt
    (by positivity : ε^2+x^2≠0)
  apply l.congr_deriv
  unfold step round
  ring

theorem step_deriv (h : 0<ε) (x : ℝ) : HasDerivAt (step ε) (curv ε x) x := by
  have c := round_pos h x
  apply ((hasDerivAt_id' x).div (round_deriv h x) c.ne').congr_deriv
  unfold step curv
  field_simp
  linarith only [round_sq ε x]

theorem curv_bounds (h : 0<ε) (x : ℝ) :
    0≤curv ε x ∧ curv ε x≤1/ε ∧ x^2*curv ε x≤ε ∧
    0≤round ε x-step ε x*x ∧ round ε x-step ε x*x≤ε := by
  have p := round_pos h x
  have q := (round_min ε x).2
  have u : x^2≤round ε x^2 := by rw [round_sq];exact le_add_of_nonneg_left (sq_nonneg _)
  have v : ε^2≤ε*round ε x := by nlinarith only [mul_le_mul_of_nonneg_left q h.le]
  have a : ε^3≤round ε x^3 := pow_le_pow_left₀ h.le q _
  unfold curv step
  refine ⟨by positivity,?_,?_,?_,?_⟩
  · field_simp;linarith only [a]
  · field_simp;linarith only [mul_le_mul u q h.le (sq_nonneg _)]
  · field_simp;linarith only [u]
  field_simp;linarith only [v,round_sq ε x]

end

/-! ## A uniform lower support for the regularized weighted variation -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

def surface (ε k x u : ℝ) := weight k x*round ε u
def horizontal (ε k x u : ℝ) := co k x*round ε u
def vertical (ε k x u : ℝ) := weight k x*step ε u

theorem surface_support (h : 0<ε) (i : |x|≤M) (j : |y|≤M) (k u v : ℝ) :
    horizontal ε k x u*(y-x)+vertical ε k x u*(v-u)≤
      surface ε k y v-surface ε k x u+(M+|k|)*((x-y)^2+(u-v)^2) := by
  have p := mul_le_mul_of_nonneg_right (weight_support k x y) (round_pos h u).le
  have q := mul_le_mul_of_nonneg_left (round_support h u v) (sq_nonneg (ramp k x))
  have m := add_nonneg ((abs_nonneg _).trans i) (abs_nonneg k)
  have b := mul_le_mul (weight_diff (k:=k) i j) (round_dist h u v)
    (abs_nonneg _) (mul_nonneg (by linarith only [m]) (abs_nonneg _))
  rw [←abs_mul] at b
  have d := mul_le_mul_of_nonneg_left
    (show 2*|x-y| * |u-v|≤(x-y)^2+(u-v)^2 by
      linarith only [sq_nonneg (|x-y|-|u-v|),sq_abs (x-y),sq_abs (u-v)]) m
  have r := (neg_le_abs _).trans b
  change weight k x*_≤weight k x*_ at q
  unfold horizontal vertical surface
  linarith only [p,q,r,d]

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.surface_support
