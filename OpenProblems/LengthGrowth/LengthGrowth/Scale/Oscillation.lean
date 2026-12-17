import LengthGrowth.Scale.Average

/-! Local integral and variation estimates. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Scale
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

abbrev band := Icc (-1:ℝ) 1

theorem stripe {a : ℝ} (h : a ∈ band) : |a| ≤ 1 := abs_le.mpr h

theorem mean_bound {g : ℝ → ℝ} (cg : Continuous g) {f : ℝ → G}
    (b : ∀ u ∈ band, ‖f u‖ ≤ g u) :
    ‖∫ u in (-1:ℝ)..1, f u‖ ≤ ∫ u in (-1:ℝ)..1, g u :=
  intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
    (Eventually.of_forall fun u hu => b u ⟨hu.1.le,hu.2⟩) (cg.intervalIntegrable ..)

theorem mean_sup {c : ℝ} {f : ℝ → G} (b : ∀ u ∈ band, ‖f u‖ ≤ c) :
    ‖∫ u in (-1:ℝ)..1, f u‖ ≤ 2*c := by
  have h := mean_bound (continuous_const (y:=c)) b
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  linarith only [h]

theorem avg_sup {w : ℝ → ℝ} {c : ℝ} {f : ℝ → G} {x : ℝ}
    (b : ∀ u ∈ band, |w u| * ‖f (x-u)‖ ≤ c) : ‖avg w f x‖ ≤ 2*c := by
  apply mean_sup
  intro u hu
  rw [norm_smul,Real.norm_eq_abs]
  exact b u hu

theorem avg_prob {c : ℝ} {f : ℝ → G} {x : ℝ}
    (b : ∀ u ∈ band, ‖f (x-u)‖ ≤ c) : ‖avg ρ f x‖ ≤ c := by
  have k : ‖avg ρ f x‖ ≤ ∫ u in (-1:ℝ)..1, ρ u * c := by
    apply mean_bound (cρ.mul continuous_const)
    intro u hu
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (ρpos u)]
    exact mul_le_mul_of_nonneg_left (b u hu) (ρpos u)
  rwa [intervalIntegral.integral_mul_const,mass,one_mul] at k

theorem avg_abs {c : ℝ} {f : ℝ → G} {w g : ℝ → ℝ} {x : ℝ} (cg : Continuous g)
    (b : ∀ u ∈ band, |w u| * ‖f (x-u)‖ ≤ c * g u) :
    ‖avg w f x‖ ≤ c * ∫ u in (-1:ℝ)..1, g u := by
  rw [← intervalIntegral.integral_const_mul]
  apply mean_bound (continuous_const.mul cg)
  intro u hu
  rw [norm_smul,Real.norm_eq_abs]
  exact b u hu

theorem avg_cs {c : ℝ} {f : ℝ → G} {w g h : ℝ → ℝ} {x : ℝ}
    (cg : Continuous g) (ch : Continuous h)
    (b : ∀ u ∈ band, |w u| * ‖f (x-u)‖ ≤ c * (g u * h u)) (hc : 0 ≤ c) :
    ‖avg w f x‖ ≤ c * (√(∫ u in (-1:ℝ)..1, g u^2) * √(∫ u in (-1:ℝ)..1, h u^2)) := by
  apply (avg_abs (g:=fun u => |g u*h u|) (cg.mul ch).abs (c:=c) (fun u hu =>
    (b u hu).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hc))).trans
  exact mul_le_mul_of_nonneg_left (int_abs_mul_le cg ch (by norm_num)) hc

theorem avg_l2 {c : ℝ} {f : ℝ → G} {w g : ℝ → ℝ} {x : ℝ}
    (cg : Continuous g) (b : ∀ u ∈ band, |w u| * ‖f (x-u)‖ ≤ c * g u) (hc : 0 ≤ c) :
    ‖avg w f x‖ ≤ 2*c * √(∫ u in (-1:ℝ)..1, g u^2) := by
  have k := avg_cs (f:=f) (w:=w) (x:=x) (g:=fun _ => 1) continuous_const cg
    (fun u hu => by simpa only [one_mul] using b u hu) hc
  simp only [one_pow,intervalIntegral.integral_const,smul_eq_mul,mul_one] at k
  refine k.trans ?_
  rw [← mul_assoc,mul_comm (2:ℝ)]
  gcongr
  norm_num

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem stripe_mono {u z : ℝ} (h : z ∈ [[0,u]]) : |z| ≤ |u| := by
  rcases mem_uIcc.mp h with k|k
  · rw [abs_of_nonneg k.1,abs_of_nonneg (k.1.trans k.2)]
    exact k.2
  · rw [abs_of_nonpos k.2,abs_of_nonpos (k.1.trans k.2)]
    exact neg_le_neg k.1

theorem ρ_mono {u z : ℝ} (hu : u ∈ band) (hz : z ∈ [[0,u]]) : ρ u ≤ ρ z := by
  have uz := pow_le_pow_left₀ (abs_nonneg _) (stripe_mono hz) 2
  have u1 := pow_le_pow_left₀ (abs_nonneg _) (stripe hu) 2
  simp only [sq_abs,one_pow] at uz u1
  unfold ρ
  gcongr

theorem osc_base [CompleteSpace G] {f g : ℝ → G} (cg : Continuous g)
    (d : ∀ y, HasDerivAt f (g y) y) (x u : ℝ) :
    ‖f (x-u)-f x‖ ≤ ∫ z in min 0 u..max 0 u, ‖g (x-z)‖ := by
  let j := fun z => -g (x-z)
  have k : Continuous j := (cg.comp (continuous_const.sub continuous_id)).neg
  have dj (z : ℝ) : HasDerivAt (fun y => f (x-y)) (j z) z :=
    (d (x-z)).comp_const_sub x
  have a := intervalIntegral.norm_integral_le_integral_norm_uIoc
    (f:=j) (a:=0) (b:=u) (μ:=volume)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => dj z)
    (k.intervalIntegrable ..),sub_zero] at a
  rw [intervalIntegral.integral_of_le (min_le_max ..)]
  simpa only [j,norm_neg,uIoc] using a

theorem local_osc [CompleteSpace G] {f g : ℝ → G} (cg : Continuous g)
    (d : ∀ y, HasDerivAt f (g y) y) {x u c : ℝ} (hu : u ∈ band) (hc : 0 ≤ c)
    {h : ℝ → ℝ} (ch : Continuous h) (nh : ∀ z, 0 ≤ h z)
    (point : ∀ z ∈ [[0,u]], c * ‖g (x-z)‖^2 ≤ h z) :
    c * ‖f (x-u)-f x‖^2 ≤ ∫ z in (-1:ℝ)..1, h z := by
  have L : (-1:ℝ) ≤ min 0 u := le_min (by norm_num) hu.1
  have R : max 0 u ≤ 1 := max_le zero_le_one hu.2
  have m : min 0 u ≤ max 0 u := min_le_max
  have len : max 0 u - min 0 u ≤ 1 := by
    rcases le_total 0 u with a|a
    · rw [max_eq_right a,min_eq_left a,sub_zero]
      exact hu.2
    · rw [max_eq_left a,min_eq_right a,zero_sub]
      exact neg_le.mp hu.1
  have b : Continuous (fun z => ‖g (x-z)‖) :=
    (cg.comp (continuous_const.sub continuous_id)).norm
  have i := sq_mass m b
  simp only [abs_of_nonneg (norm_nonneg _)] at i
  apply le_trans _ (intervalIntegral.integral_mono_interval L m R
    (Eventually.of_forall nh) (ch.intervalIntegrable ..))
  apply le_trans _ (intervalIntegral.integral_mono_on m
    ((continuous_const.mul (b.pow 2)).intervalIntegrable ..)
    (ch.intervalIntegrable ..) point)
  simp only [Pi.mul_apply,Pi.pow_apply,intervalIntegral.integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hc
  refine (pow_le_pow_left₀ (norm_nonneg _) (osc_base cg d x u) 2).trans (i.trans ?_)
  exact mul_le_of_le_one_left (intervalIntegral.integral_nonneg_of_forall m
    (fun z => sq_nonneg _)) len

end

end LengthGrowth.Scale
