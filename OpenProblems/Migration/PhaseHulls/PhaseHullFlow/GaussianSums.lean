import PhaseHullFlow.GaussianError

/-! # Finite spatial sums and boundary terms -/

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

def images (P : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | n+1 => fun x => images P f n x+f (x-(n+1:ℝ)*P)+f (x+(n+1:ℝ)*P)

theorem ims_zero (h : ∀ x,0≤f x) (P x : ℝ) (n : ℕ) :
    f x ≤ images P f n x := by
  induction n with
  | zero => exact le_refl _
  | succ n ih => simp only [images];exact ih.trans ((le_add_of_nonneg_right (h _)).trans (le_add_of_nonneg_right (h _)))

theorem ims_edge (P x : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    images P f n (x+P)-images P f n x=f (x+(n+1:ℝ)*P)-f (x-n*P) := by
  induction n with
  | zero => simp [images]
  | succ n ih =>
    simp only [images,Nat.cast_add,Nat.cast_one]
    rw [show x+P-(n+1:ℝ)*P=x-n*P by ring,show x+P+(n+1:ℝ)*P=x+(n+1+1:ℝ)*P by ring]
    linarith only [ih]

theorem ims_deriv (u : ∀ x,HasDerivAt f (g x) x) (P : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (images P f n) (images P g n x) x := by
  induction n with
  | zero => exact u _
  | succ n ih =>
    have a := (u (x-(n+1:ℝ)*P)).comp x ((hasDerivAt_id' x).sub_const ((n+1:ℝ)*P))
    have b := (u (x+(n+1:ℝ)*P)).comp x ((hasDerivAt_id' x).add_const ((n+1:ℝ)*P))
    simpa only [images,Function.comp_def,mul_one] using (ih.fun_add a).fun_add b

theorem ims_linear (u : ∀ x,f x=a*g x) (P : ℝ) (n : ℕ) (x : ℝ) :
    images P f n x=a*images P g n x := by
  induction n with
  | zero => exact u _
  | succ n ih => simp only [images,ih,u];ring

theorem ims_ct (u : Continuous f) (P : ℝ) (n : ℕ) :
    Continuous (images P f n) := by
  induction n with
  | zero => exact u
  | succ n ih =>
    rw [images]
    exact (ih.add (u.comp (continuous_id.sub continuous_const))).add
      (u.comp (continuous_id.add continuous_const))
end Angular

end

/-! ## Integral over a period of a finite Gaussian sum -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

theorem join (u : Continuous f) (x y z : ℝ) :
    (∫ v in x..y,f v)+(∫ v in y..z,f v)=∫ v in x..z,f v :=
  intervalIntegral.integral_add_adjacent_intervals (u.intervalIntegrable _ _)
    (u.intervalIntegrable _ _)

theorem ims_mass (u : Continuous f) (P x : ℝ) (n : ℕ) :
    (∫ v in x..x+P,images P f n v)=∫ v in x-n*P..x+(n+1:ℝ)*P,f v := by
  induction n with
  | zero => simp [images]
  | succ n ih =>
    have l : Continuous (fun v => f (v-(n+1:ℝ)*P)) := u.comp (continuous_id.sub continuous_const)
    have r : Continuous (fun v => f (v+(n+1:ℝ)*P)) := u.comp (continuous_id.add continuous_const)
    have m := ims_ct u P n
    simp only [images,Nat.cast_add,Nat.cast_one]
    rw [intervalIntegral.integral_add ((m.fun_add l).intervalIntegrable _ _) (r.intervalIntegrable _ _),
      intervalIntegral.integral_add (m.intervalIntegrable _ _) (l.intervalIntegrable _ _),
      intervalIntegral.integral_comp_sub_right,intervalIntegral.integral_comp_add_right,ih,
      show x+P-(n+1:ℝ)*P=x-n*P by ring,show x+P+(n+1:ℝ)*P=x+(n+1+1:ℝ)*P by ring,
      add_comm (∫ v in x-n*P..x+(n+1:ℝ)*P,f v),join u,join u]

theorem bell_ct (k : ℝ) : Continuous (bell k) :=
  (continuous_const.mul (continuous_id.pow 2)).rexp

theorem ims_bell_mass (p : 0<P) (j : 0<k) (x : ℝ) (n : ℕ) :
    (∫ v in 0..P,images P (bell k) n (v-x)) ≤ √(π/k) := by
  rw [intervalIntegral.integral_comp_sub_right,zero_sub,show P-x= -x+P by ring,
    ims_mass (bell_ct k),intervalIntegral.integral_of_le (by
      linarith only [p,show 0≤(n:ℝ)*P by positivity])]
  exact (setIntegral_le_integral (integrable_exp_neg_mul_sq j)
    (Eventually.of_forall fun x => (exp_pos _).le)).trans_eq (integral_gaussian k)
end Angular

end

/-! ## A decreasing-sum estimate on the centered spatial cell -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

theorem bell_le {z : ℝ} (j : 0<k) (l : x≤y^2) (h : z^2≤x) : bell k y ≤ bell k z :=
  exp_le_exp.mpr (mul_le_mul_of_nonpos_left (h.trans l) (neg_nonpos.mpr j.le))

theorem half_cell (p : 0<P) (j : 0<k) (i : |x|≤P/2) (n : ℕ) :
    P*(images P (bell k) n x-1) ≤ 4*(∫ v in 0..n*P/2,bell k v) := by
  induction n with
  | zero =>
    simp only [images,Nat.cast_zero,zero_mul,zero_div,intervalIntegral.integral_same,mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos p.le (sub_nonpos.mpr
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr j.le) (sq_nonneg _))))
  | succ n ih =>
    let a := n*P/2
    let b := (n+1:ℝ)*P/2
    have u : 0≤a := by unfold a;positivity
    have l : a≤b := by unfold a b;linarith only [p]
    have m (y : ℝ) (v : b≤|y|) : P*bell k y≤2*(∫ v in a..b,bell k v) := by
      have f := intervalIntegral.integral_mono_on (μ:=volume) l
        (f:=fun _ => bell k y) intervalIntegrable_const ((bell_ct k).intervalIntegrable _ _)
        (fun z w => by
          have o := pow_le_pow_left₀ (u.trans w.1) (w.2.trans v) 2
          rw [sq_abs] at o
          exact bell_le j o le_rfl)
      rw [intervalIntegral.integral_const,smul_eq_mul,
        show b-a=P/2 by unfold b a;ring] at f
      linarith only [f]
    have t : 0≤(n:ℝ)*P := by positivity
    have r₁ := m (x-(n+1:ℝ)*P) (le_trans (by unfold b;linarith only [(abs_le.mp i).2,t])
      (neg_le_abs _))
    have r₂ := m (x+(n+1:ℝ)*P) (le_trans (by unfold b;linarith only [(abs_le.mp i).1,t])
      (le_abs_self _))
    simp only [images,Nat.cast_add,Nat.cast_one]
    rw [←join (bell_ct k) 0 a b]
    linarith only [r₁,r₂,ih]
end Angular

end

/-! ## Uniform upper bound for all Gaussian partial sums on one period -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

def ceiling (P k : ℝ) := 1+2/P*√(π/k)

theorem mid_bound (p : 0<P) (j : 0<k) (i : |x|≤P/2) (n : ℕ) :
    images P (bell k) n x ≤ ceiling P k := by
  have b := half_cell p j i n
  rw [intervalIntegral.integral_of_le (by positivity)] at b
  have e : (∫ v in Ioc 0 (n*P/2),bell k v) ≤ √(π/k)/2 :=
    (setIntegral_mono_set (t:=Ioi (0:ℝ)) (integrable_exp_neg_mul_sq j).integrableOn
      (Eventually.of_forall fun _ => (exp_pos _).le)
      (Eventually.of_forall fun _ w => w.1)).trans_eq (integral_gaussian_Ioi k)
  unfold ceiling
  field_simp
  linarith only [b,e]

theorem ims_bound (p : 0<P) (j : 0<k) (i : |x|≤P) (n : ℕ) :
    images P (bell k) n x ≤ ceiling P k := by
  by_cases l : |x|≤P/2
  · exact mid_bound p j l n
  have m (s) : 0≤bell k s := (exp_pos _).le
  rcases le_total 0 x with y|y
  · rw [abs_of_nonneg y] at i l
    have t : |x-P|≤P/2 := by rw [abs_le];constructor <;> linarith
    refine le_trans ?_ (mid_bound p j t (n+1))
    have v := ims_edge P (x-P) (bell k) n
    rw [sub_add_cancel] at v
    simp only [images]
    linarith only [v,m (x-P-n*P),m (x-P-(n+1:ℝ)*P)]
  rw [abs_of_nonpos y] at i l
  have t : |x+P|≤P/2 := by rw [abs_le];constructor <;> linarith
  refine le_trans ?_ (mid_bound p j t (n+1))
  have v := ims_edge P x (bell k) n
  simp only [images]
  rw [show x+P-(n+1:ℝ)*P=x-n*P by ring]
  linarith only [v,m (x+(n+1:ℝ)*P),m (x+P+(n+1:ℝ)*P)]
end Angular

end

/-! ## The two seam errors vanish for Gaussian partial sums -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

variable {δ α Λ γ ν T R : ℝ} {p m F A Z Q B J : ℝ → ℝ}
namespace Angular

theorem tails (v : 0<γ) (p : 0<t) (ν : ℝ) {y : ℕ → ℝ}
    (h : Tendsto (fun n => y n^2) atTop atTop) :
    Tendsto (fun n => weight γ ν t (y n)) atTop (𝓝 0) ∧
    Tendsto (fun n => first γ ν t (y n)) atTop (𝓝 0) := by
  let k := γ/t
  have r := h.const_mul_atTop (show 0<k from div_pos v p)
  have e : Tendsto (fun n => bell k (y n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,bell,neg_mul] using tendsto_exp_neg_atTop_nhds_zero.comp r
  have d : Tendsto (fun n => y n^2*bell k (y n)) atTop (𝓝 0) := by
    have m := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp r).const_mul k⁻¹
    simpa only [Function.comp_def,bell,neg_mul,pow_one,←mul_assoc,mul_zero,
      inv_mul_cancel₀ (div_pos v p).ne',k,one_mul] using m
  have g : Tendsto (fun n => y n*bell k (y n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have u := d.add e
    rw [zero_add] at u
    apply squeeze_zero (fun _ => abs_nonneg _) _ u
    intro n
    rw [abs_mul,abs_of_pos (show 0<bell k (y n) from exp_pos _),←add_one_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_abs (y n),sq_nonneg (|y n|-1)])
      (exp_pos _).le
  constructor
  · simpa only [factor p,mul_zero,k] using e.const_mul (t^(-ν))
  have z := g.const_mul (-2*γ/t*t^(-ν))
  rw [mul_zero] at z
  apply z.congr'
  filter_upwards with n
  rw [first,factor p]
  unfold k
  ring

theorem seams (p : 0<P) (v : 0<γ) (e : 0<t) (ν x : ℝ) :
    Tendsto (fun n => images P (weight γ ν t) n (P-x)-images P (weight γ ν t) n (0-x))
      atTop (𝓝 0) ∧
    Tendsto (fun n => images P (first γ ν t) n (P-x)-images P (first γ ν t) n (0-x))
      atTop (𝓝 0) := by
  have r := tendsto_natCast_atTop_atTop (R:=ℝ)
  have a := tendsto_atTop_add_const_left _ (-x) ((tendsto_atTop_add_const_right _ 1 r).atTop_mul_const p)
  have b := tendsto_atTop_add_const_left _ x (r.atTop_mul_const p)
  have z := tendsto_pow_atTop (α:=ℝ) (n:=2) (by decide)
  have f := tails v e ν (y:=fun n => -x+(n+1:ℝ)*P) (z.comp a)
  have g := tails v e ν (y:=fun n => -x-n*P) (by
    simpa only [Function.comp_def,sub_eq_add_neg,←neg_add,neg_sq,add_comm] using z.comp b)
  simp only [zero_sub,show P-x= -x+P by ring,ims_edge]
  simpa only [sub_zero] using And.intro (f.1.sub g.1) (f.2.sub g.2)
end Angular

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Angular.ims_edge
#print axioms MigrationGeometry.PhaseHulls.Angular.ims_deriv
#print axioms MigrationGeometry.PhaseHulls.Angular.ims_mass
#print axioms MigrationGeometry.PhaseHulls.Angular.ims_bell_mass
#print axioms MigrationGeometry.PhaseHulls.Angular.half_cell
#print axioms MigrationGeometry.PhaseHulls.Angular.ims_bound
#print axioms MigrationGeometry.PhaseHulls.Angular.tails
#print axioms MigrationGeometry.PhaseHulls.Angular.seams
