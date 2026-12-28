import PhaseHullFlow.AngularVariation
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Backward Euler error of the Gaussian test -/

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

def bell (k x : ℝ) := exp (-k*x^2)
def weight (γ ν t x : ℝ) := exp (-ν*log t-γ*x^2/t)
def first (γ ν t x : ℝ) := (-2*γ*x/t)*weight γ ν t x
def second (γ ν t x : ℝ) := (4*γ^2*x^2/t^2-2*γ/t)*weight γ ν t x
def clockD (γ ν t x : ℝ) := (γ*x^2/t^2-ν/t)*weight γ ν t x
def clockDD (γ ν t x : ℝ) :=
  ((γ*x^2/t-ν-1)^2-(ν+1))/t^2 * weight γ ν t x

theorem factor (p : 0<t) :
    weight γ ν t x = t^(-ν)*bell (γ/t) x := by
  rw [weight,Real.rpow_def_of_pos p,bell,←exp_add]
  congr 1
  ring

theorem spatial (γ ν t x : ℝ) :
    HasDerivAt (weight γ ν t) (first γ ν t x) x := by
  apply (((((hasDerivAt_id' x).fun_pow 2).const_mul γ).div_const t).const_sub
    (-ν*log t)).exp.congr_deriv
  unfold first weight;ring

theorem spatial_twice (γ ν t x : ℝ) :
    HasDerivAt (first γ ν t) (second γ ν t x) x := by
  apply ((((hasDerivAt_id' x).const_mul (-2*γ)).div_const t).fun_mul
    (spatial γ ν t x)).congr_deriv
  unfold first second;ring

theorem w_time (p : 0<t) (γ ν x : ℝ) :
    HasDerivAt (fun s => weight γ ν s x) (clockD γ ν t x) t := by
  have l := (hasDerivAt_const t (γ*x^2)).fun_div (hasDerivAt_id' t) p.ne'
  have k := ((Real.hasDerivAt_log p.ne').const_mul (-ν)).fun_sub l
  apply k.exp.congr_deriv
  unfold clockD weight
  field_simp
  ring

theorem w_twice (p : 0<t) (γ ν x : ℝ) :
    HasDerivAt (fun s => clockD γ ν s x) (clockDD γ ν t x) t := by
  have l := (hasDerivAt_const t (γ*x^2)).fun_div ((hasDerivAt_id' t).fun_pow 2) (by positivity)
  have k := l.fun_sub ((hasDerivAt_const t ν).fun_div (hasDerivAt_id' t) p.ne')
  apply (k.fun_mul (w_time p γ ν x)).congr_deriv
  unfold clockD clockDD
  field_simp
  ring

structure Rates (α Λ γ ν : ℝ) : Prop where
  low : 0<α
  order : α≤Λ
  pos : 0<γ
  max : 4*Λ*γ≤1
  power : 0<ν
  small : ν≤2*α*γ
  last : ν≤1/4

theorem Rates.compare (r₀ : Rates α Λ γ ν) (u : a∈Icc α Λ) (p : 0<t) (x : ℝ) :
    a*second γ ν t x ≤ clockD γ ν t x := by
  have v := r₀.pos
  have b : 4*a*γ≤1 := le_trans (by gcongr;exact u.2) r₀.max
  have k : ν≤2*a*γ := r₀.small.trans (by gcongr;exact u.1)
  rw [second,clockD,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  field_simp
  linarith only [mul_le_mul_of_nonneg_right k p.le,
    mul_le_mul_of_nonneg_right b (mul_nonneg v.le (sq_nonneg x))]
end Angular

end

/-! ## A summable bound for the second time derivative -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

theorem poly (l : 0≤a) (y : ν∈Icc (0:ℝ) 1) :
    |(a-ν-1)^2-(ν+1)|≤16*exp (a/2) := by
  have u := Real.pow_div_factorial_le_exp (a/2) (by positivity) 2
  norm_num at u
  have v := Real.one_le_exp (show 0≤a/2 by positivity)
  rw [abs_le]
  constructor
  · linarith only [sq_nonneg (a-ν-1),v,y.2]
  nlinarith only [u,v,y.1,y.2,mul_nonneg l (add_nonneg y.1 zero_le_one),
    mul_nonneg y.1 (sub_nonneg.mpr y.2)]

theorem exp_half (p : 0<t) (γ ν x : ℝ) :
    exp (γ*x^2/t/2)*weight γ ν t x=t^(-ν)*bell (γ/(2*t)) x := by
  rw [weight,←exp_add,Real.rpow_def_of_pos p,bell,←exp_add]
  congr 1
  ring

def ddCap (ν b : ℝ) := 16/b^2*b^(-ν)

theorem curvature_bound (v : 0<γ) (k : ν∈Icc (0:ℝ) 1)
    (p : 0<b) (y : t∈Icc b T) (x : ℝ) :
    |clockDD γ ν t x|≤ddCap ν b * bell (γ/(2*T)) x := by
  have u := p.trans_le y.1
  have w : 0<weight γ ν t x := exp_pos _
  have r : 0≤γ*x^2/t := by positivity
  rw [clockDD,abs_mul,abs_of_pos w,abs_div,abs_of_pos (sq_pos_of_pos u)]
  refine (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (poly r k) (sq_nonneg t)) w.le).trans ?_
  rw [mul_div_right_comm,mul_assoc,exp_half u,←mul_assoc]
  have z : bell (γ/(2*t)) x≤bell (γ/(2*T)) x := by
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg
      (div_le_div_of_nonneg_left v.le (by positivity) (by linarith only [y.2]))) (sq_nonneg _)
  have m : 16/t^2*t^(-ν) ≤ ddCap ν b :=
    mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ p.le y.1 2))
      (Real.rpow_le_rpow_of_nonpos p y.1 (neg_nonpos.mpr k.1)) (by positivity) (by positivity)
  exact mul_le_mul m z (exp_pos _).le (by unfold ddCap;positivity)
end Angular

end

/-! ## The backward Euler error at the larger Gaussian time -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

theorem backward_step (l : s<t) (i : ∀ x∈Icc s t,HasDerivAt f (g x) x)
    (j : ∀ x∈Icc s t,HasDerivAt g (q x) x) (d₀ : ∀ x∈Icc s t,|q x|≤K) :
    f s + (t-s)*g t ≤ f t + (t-s)^2*K := by
  obtain ⟨y,a,h⟩ := exists_hasDerivAt_eq_slope f g l
    (fun x k => (i x k).continuousAt.continuousWithinAt)
    (fun x k => i x (Ioo_subset_Icc_self k))
  have z := Icc_subset_Icc a.1.le (le_refl t)
  obtain ⟨x,b,e⟩ := exists_hasDerivAt_eq_slope g q a.2
    (fun x k => (j x (z k)).continuousAt.continuousWithinAt)
    (fun x k => j x (z (Ioo_subset_Icc_self k)))
  rw [eq_div_iff (sub_pos.mpr l).ne'] at h
  rw [eq_div_iff (sub_pos.mpr a.2).ne'] at e
  have r := d₀ x (z (Ioo_subset_Icc_self b))
  have m := mul_le_mul ((le_abs_self _).trans r) (sub_le_sub_left a.1.le t)
    (sub_nonneg.mpr a.2.le) ((abs_nonneg _).trans r)
  rw [e] at m
  linarith only [h,mul_le_mul_of_nonneg_left m (sub_nonneg.mpr l.le)]

theorem Rates.backward (r₀ : Rates α Λ γ ν) (u : a∈Icc α Λ) (p : 0<b)
    (y : b≤t) (e : 0<δ) (z : t+δ≤T) (x : ℝ) :
    weight γ ν t x + δ*(a*second γ ν (t+δ) x) ≤
      weight γ ν (t+δ) x+δ^2*ddCap ν b*bell (γ/(2*T)) x := by
  have l : t<t+δ := lt_add_of_pos_right _ e
  have i (s) (v : s∈Icc t (t+δ)) := p.trans_le (y.trans v.1)
  have h := backward_step (f:=fun s => weight γ ν s x) (g:=fun s => clockD γ ν s x)
    (q:=fun s => clockDD γ ν s x) l (fun s k => w_time (i s k) _ _ _)
    (fun s k => w_twice (i s k) _ _ _) (fun s k => curvature_bound r₀.pos
      ⟨r₀.power.le,by linarith only [r₀.last]⟩ p (Icc_subset_Icc y z k) x)
  rw [add_sub_cancel_left,←mul_assoc] at h
  exact (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (r₀.compare u (i _ (right_mem_Icc.mpr l.le)) _) e.le)).trans h
end Angular

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Angular.factor
#print axioms MigrationGeometry.PhaseHulls.Angular.spatial_twice
#print axioms MigrationGeometry.PhaseHulls.Angular.w_twice
#print axioms MigrationGeometry.PhaseHulls.Angular.Rates.compare
#print axioms MigrationGeometry.PhaseHulls.Angular.curvature_bound
#print axioms MigrationGeometry.PhaseHulls.Angular.Rates.backward
