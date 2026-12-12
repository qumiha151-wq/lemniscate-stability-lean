import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Elementary estimates on a circle of circumference one. -/
noncomputable section
open Set Real MeasureTheory
namespace PenalizedMigration.AngleEnergy

abbrev av (f : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, f x

abbrev mass (f : ℝ → ℝ) : ℝ := av (fun x => f x ^ 2)

variable {f g : ℝ → ℝ} {r a b : ℝ}

theorem av_const (r : ℝ) : av (fun _ => r) = r := by
  simp [av]

theorem av_sub (hf : Continuous f) (hg : Continuous g) :
    av (fun x => f x - g x) = av f - av g :=
  intervalIntegral.integral_sub (hf.intervalIntegrable ..) (hg.intervalIntegrable ..)

theorem av_add (hf : Continuous f) (hg : Continuous g) :
    av (fun x => f x + g x) = av f + av g :=
  intervalIntegral.integral_add (hf.intervalIntegrable ..) (hg.intervalIntegrable ..)

theorem av_scale (r : ℝ) (f : ℝ → ℝ) :
    av (fun x => r * f x) = r * av f :=
  intervalIntegral.integral_const_mul ..

theorem av_mono (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ g x) : av f ≤ av g :=
  intervalIntegral.integral_mono_on zero_le_one (hf.intervalIntegrable ..)
    (hg.intervalIntegrable ..) h

theorem mass_pos (f : ℝ → ℝ) : 0 ≤ mass f :=
  intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)

theorem av_abs (f : ℝ → ℝ) : |av f| ≤ av (fun x => |f x|) := by
  simpa only [Real.norm_eq_abs] using
    (intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := f)
      (show (0:ℝ) ≤ 1 from zero_le_one))

theorem av_abs_le (hf : Continuous f) (h : ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ r) : |av f| ≤ r :=
  (av_abs _).trans ((av_mono hf.abs continuous_const h).trans_eq (av_const _))

theorem av_sq (hf : Continuous f) : (av f)^2 ≤ mass f := by
  have hi := av_mono (f := fun x => 2 * av f * f x)
    (g := fun x => f x ^ 2 + (av f)^2)
    (continuous_const.mul hf) ((hf.pow 2).add continuous_const)
    (fun x _ => by nlinarith [sq_nonneg (f x - av f)])
  rw [av_scale, av_add (f := fun x => f x ^ 2) (hf.pow 2) continuous_const, av_const] at hi
  unfold mass
  nlinarith

theorem av_abs_of_mass (hf : Continuous f) (hr : 0 ≤ r) (h : mass f ≤ r^2) :
    av (fun x => |f x|) ≤ r := by
  have hi := av_sq hf.abs
  simp only [mass,sq_abs] at hi
  exact le_of_sq_le_sq (hi.trans h) hr

theorem sub_integral_bound (hf : Continuous f)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |∫ x in a..b, f x| ≤ av (fun x => |f x|) := by
  have hi := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := f) hab
  simp only [Real.norm_eq_abs] at hi
  exact hi.trans (intervalIntegral.integral_mono_interval ha hab hb
    (Filter.Eventually.of_forall fun x => abs_nonneg (f x)) (hf.abs.intervalIntegrable ..))

theorem variation_bound (_hf : Continuous f) (hg : Continuous g)
    (hd : ∀ x, HasDerivAt f (g x) x) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    |f a - f b| ≤ av (fun x => |g x|) := by
  have aux : ∀ i j : ℝ, 0 ≤ i → i ≤ j → j ≤ 1 → |f j - f i| ≤ av (fun x => |g x|) := by
    intro i j h0 h1 h2
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (a := i) (b := j)
      (fun x _ => hd x) (hg.intervalIntegrable ..)]
    exact sub_integral_bound hg h0 h1 h2
  rcases le_total a b with h|h
  · rw [abs_sub_comm]
    exact aux a b ha.1 h hb.2
  · exact aux b a hb.1 h ha.2

theorem deviation (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ x, HasDerivAt f (g x) x) (ha : a ∈ Icc (0:ℝ) 1) :
    |f a - av f| ≤ av (fun x => |g x|) := by
  have hi := av_abs_le (f := fun x => f a - f x) (continuous_const.sub hf)
    (fun x hx => variation_bound hf hg hd ha hx)
  rwa [av_sub continuous_const hf, av_const] at hi

theorem two_derivatives {v : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hv : Continuous v) (hd : ∀ x, HasDerivAt f (g x) x)
    (he : ∀ x, HasDerivAt g (v x) x) (hp : f 1 = f 0)
    (hr : 0 ≤ r) (h : mass v ≤ r^2) (hm : |av f| ≤ r) (ha : a ∈ Icc (0:ℝ) 1) :
    |g a| ≤ r ∧ |f a| ≤ 2*r := by
  have mean : av g = 0 := by
    rw [av, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hg.intervalIntegrable ..), hp, sub_self]
  have point : ∀ x ∈ Icc (0:ℝ) 1, |g x| ≤ r := by
    intro x hx
    have hi := (deviation hg hv he hx).trans (av_abs_of_mass hv hr h)
    rwa [mean, sub_zero] at hi
  have h1 := (deviation hf hg hd ha).trans
    ((av_mono hg.abs continuous_const point).trans_eq (av_const _))
  exact ⟨point _ ha,by linarith [abs_sub_abs_le_abs_sub (f a) (av f)]⟩

end PenalizedMigration.AngleEnergy
