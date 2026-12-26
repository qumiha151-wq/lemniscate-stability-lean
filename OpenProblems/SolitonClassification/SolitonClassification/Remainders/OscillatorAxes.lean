import SolitonClassification.Remainders.AngularWindows

/-! # Moving coordinates and integration of reciprocal powers -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Remainders

section
open Exponential Excess
variable {e s t x y b a κ δ M R X L ε A B C K c u v r : ℝ} {p : Circuit} {z : Motion}
variable {φ : ℝ → ℝ} {F G : ℝ → ℂ}
variable {d : Face}
open Complex (I)
variable {U V W Z : ℂ}
variable {n : ℕ}

def fstAxis (F G : ℝ → ℂ) (x : ℝ) :=
  (cos x:ℂ)*F x-(sin x:ℂ)*G x
def sndAxis (F G : ℝ → ℂ) (x : ℝ) :=
  (sin x:ℂ)*F x+(cos x:ℂ)*G x

def Face.first (d : Face) := fstAxis d.U d.V
def Face.second (d : Face) := sndAxis d.U d.V

theorem fst_d (i : HasDerivAt F U x) (j : HasDerivAt G V x) :
    HasDerivAt (fstAxis F G) ((cos x:ℂ)*(U-G x)-(sin x:ℂ)*(V+F x)) x := by
  apply ((((Real.hasDerivAt_cos x).ofReal_comp).mul i).sub
    (((Real.hasDerivAt_sin x).ofReal_comp).mul j)).congr_deriv
  rw [Complex.ofReal_neg]
  ring

theorem snd_d (i : HasDerivAt F U x) (j : HasDerivAt G V x) :
    HasDerivAt (sndAxis F G) ((sin x:ℂ)*(U-G x)+(cos x:ℂ)*(V+F x)) x := by
  apply ((((Real.hasDerivAt_sin x).ofReal_comp).mul i).add
    (((Real.hasDerivAt_cos x).ofReal_comp).mul j)).congr_deriv
  rw [Complex.ofReal_neg]
  ring

theorem unrotate_U (d : Face) (x : ℝ) :
    d.U x=(cos x:ℂ)*d.first x+(sin x:ℂ)*d.second x := by
  have a : (sin x:ℂ)^2+(cos x:ℂ)^2=1 := by exact_mod_cast sin_sq_add_cos_sq x
  unfold Face.first Face.second fstAxis sndAxis
  linear_combination -d.U x*a

theorem unrotate_V (d : Face) (x : ℝ) :
    d.V x=(cos x:ℂ)*d.second x-(sin x:ℂ)*d.first x := by
  have a : (sin x:ℂ)^2+(cos x:ℂ)^2=1 := by exact_mod_cast sin_sq_add_cos_sq x
  unfold Face.first Face.second fstAxis sndAxis
  linear_combination -d.V x*a

theorem cos_bound (x : ℝ) (Z : ℂ) : ‖(cos x:ℂ)*Z‖≤‖Z‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)

theorem sin_bound (x : ℝ) (Z : ℂ) : ‖(sin x:ℂ)*Z‖≤‖Z‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one _)

theorem sin_short (q : 0≤x) (i : 0<δ) (Z : ℂ) :
    ‖(sin x:ℂ)*Z‖≤(x+δ)*‖Z‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((show |sin x|≤|x| from abs_sin_le_abs).trans (by rw [abs_of_nonneg q];linarith))
    (norm_nonneg _)

end

/-! ## Integrate an inverse power on a free subinterval -/

section
open Exponential Excess
variable {e s t x y b a κ δ M R X L ε A B C K c u v r : ℝ} {p : Circuit} {z : Motion}
variable {φ : ℝ → ℝ} {F G : ℝ → ℂ}
variable {d : Face}
open Complex (I)
variable {U V W Z : ℂ}
variable {n : ℕ}

theorem decay_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (i : 0<δ) (u : 0≤a) (l : a≤b) (m : 1≤n) (p : 0≤B)
    (h : ∀ x∈Icc a b, ∃ v, HasDerivAt f v x ∧ ‖v‖≤A+B/(x+δ)^(n+1)) :
    ‖f b-f a‖≤A*(b-a)+B/(a+δ)^n := by
  let R (t : ℝ) := A*(t-a)+(B/(a+δ)^n-B/(t+δ)^n)
  have w : ‖f b-f a‖≤R b := by
    refine norm_barrier (f:=fun x => f x-f a) (B:=R) (by simp [R]) ?_ (right_mem_Icc.mpr l)
    intro x j
    obtain ⟨v,d,k⟩ := h x j
    have e := add_pos_of_nonneg_of_pos (u.trans j.1) i
    have g : HasDerivAt (fun t => B/(t+δ)^n) (-(n:ℝ)*(B/(x+δ)^(n+1))) x := by
      apply ((hasDerivAt_const x B).div (((hasDerivAt_id' x).add_const δ).pow n)
        (pow_ne_zero n e.ne')).congr_deriv
      have a : (x+δ)^(n-1)*(x+δ)=(x+δ)^n := by
        rw [←pow_succ,Nat.sub_add_cancel m]
      simp only [Pi.pow_apply,zero_mul,zero_sub,mul_one]
      rw [pow_succ (x+δ) n]
      field_simp
      linear_combination -B*a
    refine ⟨v,_,d.sub_const _,((((hasDerivAt_id' x).sub_const a).const_mul A).add
      (g.const_sub _)),?_⟩
    have z : 1≤(n:ℝ) := by exact_mod_cast m
    linarith only [k,le_mul_of_one_le_left (by positivity : 0≤B/(x+δ)^(n+1)) z]
  have y := u.trans l
  unfold R at w
  linarith only [w,show 0≤B/(b+δ)^n by positivity]

end

/-! ## Include both endpoint corrections in either direction -/

section
open Exponential Excess
variable {e s t x y b a κ δ M R X L ε A B C K c u v r : ℝ} {p : Circuit} {z : Motion}
variable {φ : ℝ → ℝ} {F G : ℝ → ℂ}
variable {d : Face}
open Complex (I)
variable {U V W Z : ℂ}
variable {n : ℕ}

theorem decay_control {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E}
    (i : 0<δ) (l : 0≤L) (m : 1≤n) (p : 0≤B)
    (k : ∀ t∈Icc L X, ‖g t-f t‖≤B/(t+δ)^n)
    (h : ∀ t∈Icc L X, ∃ v, HasDerivAt g v t ∧ ‖v‖≤A+B/(t+δ)^(n+1))
    (x₀ : x∈Icc L X) (y₀ : y∈Icc L X) :
    ‖f y-f x‖≤A*|y-x|+3*(B/(L+δ)^n) := by
  have q (t : ℝ) (j : t∈Icc L X) : B/(t+δ)^n≤B/(L+δ)^n :=
    div_le_div_of_nonneg_left p (by positivity)
      (pow_le_pow_left₀ (by positivity) (add_le_add_left j.1 _) _)
  have a (x y : ℝ) (u : x∈Icc L X) (v : y∈Icc L X) (w : x≤y) :
      ‖g y-g x‖≤A*(y-x)+B/(L+δ)^n :=
    (decay_integral i (l.trans u.1) w m p (fun t j =>
      h t ⟨u.1.trans j.1,j.2.trans v.2⟩)).trans (add_le_add le_rfl (q x u))
  have e : ‖g y-g x‖≤A*|y-x|+B/(L+δ)^n := by
    rcases le_total x y with u|u
    · rw [abs_of_nonneg (sub_nonneg.mpr u)]
      exact a x y x₀ y₀ u
    rw [norm_sub_rev,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr u)]
    exact a y x y₀ x₀ u
  have d := norm_sub_le_norm_sub_add_norm_sub (f y) (g y) (f x)
  rw [norm_sub_rev (f y) (g y)] at d
  linarith only [d,norm_sub_le_norm_sub_add_norm_sub (g y) (g x) (f x),e,
    (k y y₀).trans (q y y₀),(k x x₀).trans (q x x₀)]

end

end Remainders

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Remainders.fst_d
#print axioms ClosedSimilarity.Limits.Remainders.snd_d
#print axioms ClosedSimilarity.Limits.Remainders.unrotate_U
#print axioms ClosedSimilarity.Limits.Remainders.unrotate_V
#print axioms ClosedSimilarity.Limits.Remainders.decay_integral
#print axioms ClosedSimilarity.Limits.Remainders.decay_control
