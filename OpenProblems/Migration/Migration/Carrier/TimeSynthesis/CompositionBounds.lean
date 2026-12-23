import Migration.Carrier.SlowHeat.ThinWindow

/-! # Time derivatives in the supremum and integral norms along a variable thickness -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TimeSynthesis

section
open Finset
variable {g : ℝ → ℝ} {f u v : ℝ → ℂ}
variable {n i j k J : ℕ} {A B C H R S t ξ N : ℝ}

theorem deriv_smooth (h : ContDiffAt ℝ ∞ f t) : ContDiffAt ℝ ∞ (deriv f) t := by
  have v := (h.fderiv_right (m:=∞) (by simp)).clm_apply (contDiffAt_const (c:=(1:ℝ)))
  simpa only [fderiv_apply_one_eq_deriv] using v

structure Along (g : ℝ → ℝ) (f : ℝ → ℂ) (k : ℕ) (H : ℝ) : Prop where
  smooth : ∀ t, ContDiffAt ℝ ∞ f (g t)
  bound : ∀ j≤k, ∀ t, ‖iteratedDeriv j f (g t)‖≤H

namespace Along

theorem first (h : Along g f (k+1) H) : Along g (deriv f) k H := by
  refine ⟨fun t => deriv_smooth (h.smooth t),fun j u t => ?_⟩
  rw [←iteratedDeriv_succ']
  exact h.bound (j+1) (by omega) t

theorem composite (h : Along g f k H) (s : ContDiff ℝ J g) : ContDiff ℝ J (f ∘ g) :=
  contDiff_iff_contDiffAt.mpr fun t =>
    ((h.smooth t).of_le (WithTop.coe_le_coe.mpr le_top)).comp t s.contDiffAt

theorem derivative (h : Along g f (k+1) H) (s : ContDiff ℝ (k+1) g) :
    deriv (f ∘ g) = deriv g • (deriv f ∘ g) := by
  funext t
  exact (((h.smooth t).differentiableAt (by simp)).hasDerivAt.scomp t
    ((s.differentiable (by simp)) t).hasDerivAt).deriv

theorem expand (h : Along g f (k+1) H) (s : ContDiff ℝ (k+1) g) (t : ℝ) :
    iteratedDeriv (k+1) (f ∘ g) t =
      ∑ i ∈ range (k+1), k.choose i • (iteratedDeriv (i+1) g t •
        iteratedDeriv (k-i) (deriv f ∘ g) t) := by
  have a : ContDiff ℝ k (deriv g) := (contDiff_succ_iff_deriv.mp s).2.2
  have b : ContDiff ℝ k (deriv f ∘ g) := h.first.composite (s.of_le (by simp))
  rw [iteratedDeriv_succ',h.derivative s]
  simpa only [iteratedDerivWithin_univ,iteratedDeriv_succ'] using
    iteratedDerivWithin_smul (n:=k) (mem_univ t) uniqueDiffOn_univ
      a.contDiffAt.contDiffWithinAt b.contDiffAt.contDiffWithinAt

end Along

end

/-! ## Control the supremum and the total integral by the same bound -/

section
open Finset
variable {g : ℝ → ℝ} {f u v : ℝ → ℂ}
variable {n i j k J : ℕ} {A B C H R S t ξ N : ℝ}

structure Size (u : ℝ → ℂ) (A : ℝ) : Prop where
  point : ∀ t, ‖u t‖≤A
  int : Integrable u
  mass : (∫ t, ‖u t‖) ≤ A

theorem Size.mono (h : Size u A) (e : A≤B) : Size u B :=
  ⟨fun t => (h.point t).trans e,h.int,h.mass.trans e⟩

theorem Size.sum {ι : Type} (s : Finset ι) (U : ι → ℝ → ℂ) (P : ι → ℝ)
    (h : ∀ i ∈ s, Size (U i) (P i)) :
    Size (fun t => ∑ i ∈ s, U i t) (∑ i ∈ s, P i) := by
  have a := integrable_finsetSum s (fun i e => (h i e).int)
  have b i (e : i∈s) := (h i e).int.norm
  refine ⟨fun t => (norm_sum_le _ _).trans (sum_le_sum fun i e => (h i e).point t),a,?_⟩
  apply le_trans (integral_mono a.norm (integrable_finsetSum s b) (fun t => norm_sum_le _ _))
  rw [integral_finsetSum s b]
  exact sum_le_sum fun i e => (h i e).mass

theorem Size.term (n : ℕ) (cg : Continuous g) (cf : Continuous f)
    (s : ∀ t, |g t|≤A) (h : Integrable g) (e : (∫ t, |g t|) ≤ A)
    (b : ∀ t, ‖f t‖≤B) :
    Size (fun t => n • (g t • f t)) (n*(A*B)) := by
  have p := (norm_nonneg _).trans (b 0)
  have v (t : ℝ) : ‖n • (g t • f t)‖ ≤ (n:ℝ)*(|g t| * B) := by
    apply norm_nsmul_le.trans
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (b t) (abs_nonneg _))
      (Nat.cast_nonneg _)
  have d : Continuous (fun t => n • (g t • f t)) := by fun_prop
  have r := (h.abs.mul_const B).const_mul (n:ℝ)
  have i := r.mono' d.aestronglyMeasurable (Eventually.of_forall v)
  refine ⟨fun t => (v t).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (s t) p) (Nat.cast_nonneg _)),i,?_⟩
  apply (integral_mono i.norm r v).trans
  rw [integral_const_mul,integral_mul_const]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e p) (Nat.cast_nonneg _)

structure Clock (J : ℕ) (C S : ℝ) (g : ℝ → ℝ) : Prop where
  one : 1≤C
  speed : 0≤S
  smooth : ContDiff ℝ J g
  point : ∀ i, i+1≤J → ∀ t, |iteratedDeriv (i+1) g t|≤C*S^(i+1)
  int : ∀ i, i+1≤J → Integrable (iteratedDeriv (i+1) g)
  mass : ∀ i, i+1≤J → (∫ t, |iteratedDeriv (i+1) g t|) ≤ C*S^(i+1)

end

/-! ## Every positive time derivative has the expected scale in both norms -/

section
open Finset
variable {g : ℝ → ℝ} {f u v : ℝ → ℂ}
variable {n i j k J : ℕ} {A B C H R S t ξ N : ℝ}

def rate (J : ℕ) (C : ℝ) := 2^J*C

theorem rate_one (p : 1≤C) (J : ℕ) : 1≤rate J C :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) p

theorem rate_sum (p : 1≤C) (s : 0≤S) (a : 0≤H) (r : k+1≤J) :
    ∑ i ∈ range (k+1), k.choose i * (C*S^(i+1)*(H*(rate J C*S)^(k-i))) ≤
      H*(rate J C*S)^(k+1) := by
  have b := rate_one p J
  have d := zero_le_one.trans b
  have e := zero_le_one.trans p
  have h : (∑ i ∈ range (k+1), (k.choose i:ℝ))=2^k := by
    exact_mod_cast Nat.sum_range_choose k
  calc
    _ ≤ ∑ i ∈ range (k+1), (k.choose i:ℝ)*(C*H*S^(k+1)*rate J C^k) := by
      refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have w := Finset.mem_range.mp hi
      calc
        _ = C*H*(S^(i+1)*S^(k-i))*rate J C^(k-i) := by rw [mul_pow]; ring
        _ ≤ _ := by
          rw [←pow_add,show i+1+(k-i)=k+1 by omega]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ b (by omega)) (by positivity)
    _ ≤ _ := by
      rw [←sum_mul,h]
      have z : (2:ℝ)^k*C≤rate J C :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) e
      rw [mul_pow (rate J C),pow_succ (rate J C)]
      linarith only [mul_le_mul_of_nonneg_right z
        (by positivity : 0≤H*S^(k+1)*rate J C^k)]

theorem Clock.composition (s : Clock J C S g) (a : 0≤H) (r : k≤J) (u : Along g f k H) :
    (∀ t, ‖iteratedDeriv k (f ∘ g) t‖≤H*(rate J C*S)^k) ∧
    (0<k → Size (iteratedDeriv k (f ∘ g)) (H*(rate J C*S)^k)) := by
  induction k using Nat.strong_induction_on generalizing f with
  | h k ih =>
    cases k with
    | zero =>
      have l := u.bound 0 le_rfl
      simpa only [iteratedDeriv_zero,Function.comp_apply,pow_zero,mul_one,
        lt_self_iff_false,false_implies,and_true] using l
    | succ k =>
      let T := rate J C*S
      let b (i : ℕ) := (k.choose i:ℝ)*(C*S^(i+1)*(H*T^(k-i)))
      let v (i : ℕ) (t : ℝ) := k.choose i • (iteratedDeriv (i+1) g t •
        iteratedDeriv (k-i) (deriv f ∘ g) t)
      have d (i : ℕ) (hi : i∈range (k+1)) : Size (v i) (b i) := by
        have l : i+1≤J := le_trans (Finset.mem_range.mp hi) r
        have c : Along g (deriv f) (k-i) H :=
          ⟨u.first.smooth,fun j h => u.first.bound j (by omega)⟩
        have w := (ih (k-i) (by omega) (by omega) c).1
        exact Size.term _
          (s.smooth.continuous_iteratedDeriv _ (by exact_mod_cast l))
          ((c.composite s.smooth).continuous_iteratedDeriv _ (by exact_mod_cast
            (show k-i≤J by omega))) (s.point i l) (s.int i l) (s.mass i l) w
      have e : iteratedDeriv (k+1) (f ∘ g) = fun t => ∑ i ∈ range (k+1), v i t :=
        funext (u.expand (s.smooth.of_le (by exact_mod_cast r)))
      have q := (Size.sum _ v b d).mono (rate_sum s.one s.speed a r)
      rw [e]
      exact ⟨q.point,fun _ => q⟩

end

/-! ## Subtract the common tail and keep the sharper first variation -/

section
open Finset
variable {g : ℝ → ℝ} {f : ℝ → ℂ}
variable {n i j k J : ℕ} {A B C H R S t ξ N : ℝ}
variable {a b l V : ℝ}

structure OnBand (a b : ℝ) (J : ℕ) (H : ℝ) (f : ℝ → ℂ) : Prop where
  pos : 0≤H
  smooth : ∀ x ∈ Icc a b, ContDiffAt ℝ ∞ f x
  bound : ∀ j≤J, ∀ x ∈ Icc a b, ‖iteratedDeriv j f x‖≤H

structure Run (a b l : ℝ) (J : ℕ) (C S V : ℝ) (g : ℝ → ℝ) : Prop extends Clock J C S g where
  inside : ∀ t, g t ∈ Icc a b
  limit : l ∈ Icc a b
  dist : Integrable (fun t => g t - l)
  distBound : (∫ t, |g t-l|) ≤ V
  variation : (∫ t, |deriv g t|) ≤ V

def remainder (g : ℝ → ℝ) (l : ℝ) (f : ℝ → ℂ) (t : ℝ) := f (g t)-f l

theorem OnBand.along (h : OnBand a b J H f) (u : Run a b l J C S V g) (k : ℕ) (r : k≤J) :
    Along g f k H :=
  ⟨fun t => h.smooth _ (u.inside t),fun i w t => h.bound i (w.trans r) _ (u.inside t)⟩

theorem OnBand.lipschitz (h : OnBand a b J H f) (r : 1≤J)
    {x y : ℝ} (p : x ∈ Icc a b) (q : y ∈ Icc a b) :
    ‖f x-f y‖≤H*|x-y| := by
  have v := h.bound 1 r
  rw [iteratedDeriv_one] at v
  exact (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (h.smooth t ht).differentiableAt (by simp)) v q p

namespace Run

variable (u : Run a b l J C S V g) (h : OnBand a b J H f)
include u h

theorem rem_smooth : ContDiff ℝ J (remainder g l f) :=
  ((h.along u J le_rfl).composite u.smooth).sub contDiff_const

theorem rem_bound (r : 1≤J) :
    Integrable (remainder g l f) ∧ (∫ t, ‖remainder g l f t‖) ≤ H*V := by
  have q (t : ℝ) := h.lipschitz r (u.inside t) u.limit
  have v := u.dist.abs.const_mul H
  have i : Integrable (remainder g l f) := v.mono'
    (u.rem_smooth h).continuous.aestronglyMeasurable (Eventually.of_forall q)
  refine ⟨i,(integral_mono i.norm v q).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left u.distBound h.pos

theorem rem_jet (p : 0<k) (r : k≤J) :
    Size (iteratedDeriv k (remainder g l f)) (H*(rate J C*S)^k) := by
  have w := h.along u k r
  have e : iteratedDeriv k (remainder g l f)=iteratedDeriv k (f ∘ g) := by
    funext t
    rw [show remainder g l f = fun t => (f ∘ g) t - f l from rfl,
      iteratedDeriv_fun_sub ((w.composite u.smooth).contDiffAt.of_le (by exact_mod_cast r))
        contDiffAt_const,iteratedDeriv_const,if_neg p.ne',sub_zero]
  rw [e]
  exact (u.composition h.pos r w).2 p

theorem rem_variation (r : 1≤J) :
    (∫ t, ‖deriv (remainder g l f) t‖) ≤ H*V := by
  have s := h.along u 1 r
  have d : Differentiable ℝ g := u.smooth.differentiable (by simp; omega)
  have e (t : ℝ) : ‖deriv (remainder g l f) t‖≤H*|deriv g t| := by
    have a := ((s.smooth t).differentiableAt (by simp)).hasDerivAt
    have m : HasDerivAt (remainder g l f) (deriv g t • deriv f (g t)) t :=
      (a.scomp t (d t).hasDerivAt).sub_const _
    have b := s.bound 1 le_rfl t
    rw [iteratedDeriv_one] at b
    rw [m.deriv,norm_smul,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right b (abs_nonneg _)
  have v := (u.rem_jet h zero_lt_one r).int.norm
  have y := (u.int 0 r).abs.const_mul H
  rw [iteratedDeriv_one] at v y
  apply (integral_mono v y e).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left u.variation h.pos

end Run

end

end TimeSynthesis

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TimeSynthesis.Along.expand
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Size.sum
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Size.term
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Clock.composition
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Run.rem_bound
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Run.rem_jet
#print axioms MigrationGeometry.Carrier.TimeSynthesis.Run.rem_variation
