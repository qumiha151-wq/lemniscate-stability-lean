import PhaseHullFlow.SlopeWeights

/-! # The regularized weighted length derivative -/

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

def test (ε k : ℝ) (f g : ℝ → ℝ) (x : ℝ) :=
  horizontal ε k (f x) (g x)-deriv (fun y => vertical ε k (f y) (g y)) x

def evaluated (ε k x u v : ℝ) :=
  co k x*(round ε u-step ε u*u)-weight k x*curv ε u*v

theorem formula (h : 0<ε) (i : AbsolutelyContinuousOnInterval f 0 P)
    (j : AbsolutelyContinuousOnInterval g 0 P)
    (m : ∀ᵐ x,x∈uIoc 0 P → deriv f x=g x) :
    ∀ᵐ x,x∈uIoc 0 P → test ε k f g x=evaluated ε k (f x) (g x) (deriv g x) := by
  filter_upwards [i.ae_differentiableAt,j.ae_differentiableAt,m] with x a b w z
  have l := uIoc_subset_uIcc z
  have r : HasDerivAt (fun y => weight k (f y)) (co k (f x)*deriv f x) x :=
    (weight_slope _ _).comp _ (a l).hasDerivAt
  have s : HasDerivAt (fun y => step ε (g y)) (curv ε (g x)*deriv g x) x :=
    (step_deriv h _).comp _ (b l).hasDerivAt
  unfold test horizontal vertical evaluated
  rw [(r.fun_mul s).deriv,w z]
  ring

theorem test_bounds (h : 0<ε) (i : |x|≤M) (k u : ℝ) :
    0≤co k x*(round ε u-step ε u*u) ∧
    co k x*(round ε u-step ε u*u)≤2*(M+|k|)*ε ∧
    0≤weight k x*curv ε u ∧ weight k x*curv ε u≤(M+|k|)^2/ε := by
  have a := ramp_ge k x
  obtain ⟨p,l,_,j,w⟩ := curv_bounds h u
  have z : 0≤weight k x := sq_nonneg _
  have d : co k x≤2*(M+|k|) := mul_le_mul_of_nonneg_left (ramp_bound i) (by norm_num)
  refine ⟨mul_nonneg (mul_nonneg (by norm_num) a) j,mul_le_mul d w j
    ((mul_nonneg (by norm_num) a).trans d),mul_nonneg z p,?_⟩
  simpa only [←mul_div_assoc,mul_one] using mul_le_mul (weight_bound (k:=k) i) l p (sq_nonneg _)

theorem test_sq (h : 0<ε) (i : |x|≤M) (k u v : ℝ) :
    evaluated ε k x u v ^ 2≤2*(2*(M+|k|)*ε)^2+2*((M+|k|)^2/ε)^2*v^2 := by
  obtain ⟨a,b,c,d⟩ := test_bounds h i k u
  let A := co k x*(round ε u-step ε u*u)
  let B := weight k x*curv ε u
  change (A-B*v)^2≤_
  linarith only [pow_le_pow_left₀ a b 2,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ c d 2) (sq_nonneg v),sq_nonneg (A+B*v)]

end

/-! ## The first variation is an admissible square-integrable test -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

theorem compare (p : 0<P) (i : IntervalIntegrable f volume 0 P)
    (j : IntervalIntegrable g volume 0 P) (l : ∀ᵐ x,x∈uIoc 0 P → f x≤g x) :
    (∫ x in 0..P,f x)≤∫ x in 0..P,g x := by
  rw [intervalIntegral.integral_of_le p.le,intervalIntegral.integral_of_le p.le]
  rw [uIoc_of_le p.le] at l
  exact integral_mono_ae (i.1) j.1 ((ae_restrict_iff' measurableSet_Ioc).mpr l)

theorem dominated_sq (p : 0<P) (i : IntervalIntegrable f volume 0 P)
    (j : IntervalIntegrable g volume 0 P) (l : ∀ᵐ x,x∈uIoc 0 P → f x^2≤g x) :
    Sq P f ∧ normSq P f≤∫ x in 0..P,g x := by
  have m : IntervalIntegrable (fun x => f x^2) volume 0 P := by
    apply j.mono_fun' (i.def'.aestronglyMeasurable.pow 2)
    apply (ae_restrict_iff' measurableSet_uIoc).mpr
    filter_upwards [l] with x h t
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact h t
  exact ⟨⟨i,m⟩,compare p m j l⟩

theorem test_ac (h : 0<ε) (i : AbsolutelyContinuousOnInterval f 0 P)
    (j : AbsolutelyContinuousOnInterval g 0 P) (k : ℝ) :
    AbsolutelyContinuousOnInterval (fun x => surface ε k (f x) (g x)) 0 P ∧
    AbsolutelyContinuousOnInterval (fun x => horizontal ε k (f x) (g x)) 0 P ∧
    AbsolutelyContinuousOnInterval (fun x => vertical ε k (f x) (g x)) 0 P := by
  have v := ac_pow (ramp_ac k i) 2
  exact ⟨v.fun_mul (round_ac h j),((ramp_ac k i).const_mul 2).fun_mul (round_ac h j),
    v.fun_mul (step_ac h j)⟩

def chargeBound (P M k ε : ℝ) :=
  P*(2*(2*(M+|k|)*ε)^2)+2*((M+|k|)^2/ε)^2*M

theorem test_energy (p : 0<P) (v : 1≤D₀) (h : 0<ε)
    (i : AbsolutelyContinuousOnInterval f 0 P) (j : AbsolutelyContinuousOnInterval g 0 P)
    (m : ∀ᵐ x,x∈uIoc 0 P → deriv f x=g x)
    (w : Sq P (deriv g)) (l : normSq P (deriv g)≤M*D₀)
    (z : ∀ x∈Icc 0 P,|f x|≤M) (k : ℝ) :
    Sq P (test ε k f g) ∧ normSq P (test ε k f g)≤chargeBound P M k ε*D₀ := by
  let a := 2*(2*(M+|k|)*ε)^2
  let b := 2*((M+|k|)^2/ε)^2
  have u : IntervalIntegrable (fun x => a+b*(deriv g x)^2) volume 0 P :=
    intervalIntegrable_const.add (w.2.const_mul b)
  obtain ⟨_,r,t⟩ := test_ac h i j k
  have d : IntervalIntegrable (test ε k f g) volume 0 P :=
    r.continuousOn.intervalIntegrable.sub t.intervalIntegrable_deriv
  have y : ∀ᵐ x,x∈uIoc 0 P → test ε k f g x ^ 2≤a+b*deriv g x^2 := by
    filter_upwards [formula (k:=k) h i j m] with x c e
    rw [c e]
    exact test_sq h (z x (Ioc_subset_Icc_self ((uIoc_of_le p.le) ▸ e))) _ _ _
  obtain ⟨d₁,d₂⟩ := dominated_sq p d u y
  refine ⟨d₁,d₂.trans ?_⟩
  rw [intervalIntegral.integral_add intervalIntegrable_const (w.2.const_mul b),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,intervalIntegral.integral_const_mul]
  change P*a+b*normSq P (deriv g)≤(P*a+b*M)*D₀
  have j : 0≤b := by unfold b;positivity
  have i : 0≤a := by unfold a;positivity
  linarith only [mul_le_mul_of_nonneg_left l j,le_mul_of_one_le_right (mul_nonneg p.le i) v]

end

/-! ## The time derivative of the regularized variation -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

def variation (P ε k : ℝ) (X U : ℝ → ℝ → ℝ) := over P (fun s x => surface ε k (X s x) (U s x))

theorem variation_derivative (i : Strip P a b M G D N X U V)
    (z : ∀ t∈G,∀ x∈Icc 0 P,|X t x|≤M) (h : 0<ε) (k : ℝ) :
    exactDay a b G (variation P ε k X U) (fun s => pair P (test ε k (X s) (U s)) (V s)) := by
  have p := i.pos
  have v := zero_lt_one.trans_le i.cap
  have e (s) (j : s∈G) := test_energy p (i.clock.pos s) h (i.xac j) (i.ac s j)
    (i.slope s j) (i.control s j).1 (i.control s j).2 (z s j) k
  have A (s) (j : s∈G) := test_ac h (i.xac j) (i.ac s j) k
  refine i.chain (C:=M+|k|) (K:=chargeBound P M k ε)
    (S:=fun t x => vertical ε k (X t x) (U t x))
    (R:=fun t x => horizontal ε k (X t x) (U t x))
    (by positivity) (by unfold chargeBound;positivity)
    (fun s j => (A s j).1.continuousOn.intervalIntegrable)
    (fun s j => Sq.of_cont (A s j).2.1.continuousOn) ?_ (fun s j => (e s j).2)
    (fun s y t w x l => surface_support h (z _ y _ l) (z _ w _ l) k _ _)
  intro t j
  refine ⟨⟨(A t j).2.2,?_⟩,?_⟩
  · have u := sq_diff (Sq.of_cont (A t j).2.1.continuousOn) (e t j).1
    simp only [test,sub_sub_cancel] at u
    exact u.2
  rw [i.path.loop _ j,i.loop _ j]

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.formula
#print axioms MigrationGeometry.PhaseHulls.test_sq
#print axioms MigrationGeometry.PhaseHulls.test_energy
#print axioms MigrationGeometry.PhaseHulls.variation_derivative
