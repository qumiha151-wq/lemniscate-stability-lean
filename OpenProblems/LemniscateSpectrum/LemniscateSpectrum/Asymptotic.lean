import LemniscateSpectrum.Cyclic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import LemniscateSpectrum.Neutral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Separation of the nearest two phases and the exact gap limit. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace LemniscateSpectrum
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

open Real
namespace Cyclic
variable {m : ℕ}

def theta (m : ℕ) := π / m
def first (m : ℕ) := Circle.exp (theta m)
def width (m : ℕ) := ‖(first m:ℂ)-1‖

theorem theta_pos (h : 0 < m) : 0 < theta m := by unfold theta;positivity

theorem theta_le (h : 0 < m) : theta m ≤ π := by
  exact div_le_self pi_pos.le (show (1:ℝ) ≤ m by exact_mod_cast h)

theorem first_ne (h : 0 < m) : first m ≠ 1 := by
  intro e
  have a : theta m < 2*π := by linarith [theta_le h,pi_pos]
  exact a.ne (Circle.exp_injOn_Ioc (show 2*π-0 ≤ 2*π by linarith)
    ⟨theta_pos h,a.le⟩ ⟨by positivity,le_rfl⟩ (e.trans Circle.exp_two_pi.symm))

theorem width_pos (h : 0 < m) : 0 < width m :=
  norm_pos_iff.mpr (phase_ne (first_ne h))

theorem first_root (h : 0 < m) : first m ^ (2*m) = 1 := by
  have d : (m:ℝ) ≠ 0 := by positivity
  rw [first,←Circle.exp_natCast_mul,theta]
  push_cast
  rw [mul_assoc,mul_div_cancel₀ _ d,Circle.exp_two_pi]

theorem angle_grid (h : 0 < m) {z : Circle} (r : z^(2*m) = 1) :
    ∃ k : ℤ, (z:ℂ).arg = (k:ℝ)*theta m := by
  have p : Circle.exp (((2*m:ℕ):ℝ) * (z:ℂ).arg) = 1 := by
    rw [Circle.exp_natCast_mul,Circle.exp_arg,r]
  obtain ⟨k,b⟩ := Circle.exp_eq_one.mp p
  push_cast at b
  refine ⟨k,?_⟩
  rw [theta,←mul_div_assoc,eq_div_iff (by positivity : (m:ℝ) ≠ 0)]
  linarith

theorem alternatives (h : 0 < m) {z : Circle} (r : z^(2*m) = 1) :
    z = 1 ∨ z = first m ∨ z = (first m)⁻¹ ∨ 2*theta m ≤ |(z:ℂ).arg| := by
  obtain ⟨k,e⟩ := angle_grid h r
  by_cases a : k = 0
  · exact Or.inl (Circle.arg_eq_zero.mp (by simp [e,a]))
  by_cases b : k = 1
  · exact Or.inr (Or.inl ((Circle.exp_arg z).symm.trans (by rw [e,b,Int.cast_one,one_mul];rfl)))
  by_cases c : k = -1
  · right;right;left
    calc
      _ = Circle.exp (z:ℂ).arg := (Circle.exp_arg z).symm
      _ = _ := by rw [e,c,Int.cast_neg,Int.cast_one,neg_one_mul,Circle.exp_neg];rfl
  right;right;right
  have d : (2:ℤ) ≤ |k| := by
    have := le_abs_self k
    have := neg_le_abs k
    omega
  rw [e,abs_mul,abs_of_pos (theta_pos h),←Int.cast_abs]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast d) (theta_pos h).le

end Cyclic

end

section

open Real
namespace Cyclic
variable {m : ℕ}

theorem chord {x : ℝ} (p : 0 ≤ x) (b : x ≤ π) :
    ‖(Circle.exp x:ℂ) - 1‖ = 2 * sin (x/2) := by
  have u := sin_nonneg_of_nonneg_of_le_pi (x:=x/2) (by linarith) (by linarith)
  rw [Circle.coe_exp,mul_comm,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]

theorem chord_arg (z : Circle) :
    ‖(z:ℂ)-1‖ = 2*sin (|(z:ℂ).arg|/2) := by
  rw [←chord (abs_nonneg _) (Complex.abs_arg_le_pi _)]
  rcases le_total 0 (z:ℂ).arg with p|p
  · rw [abs_of_nonneg p,Circle.exp_arg]
  · rw [abs_of_nonpos p,Circle.exp_neg,Circle.exp_arg,Circle.coe_inv,
      Complex.inv_eq_conj z.norm_coe]
    simpa only [map_sub,map_one] using (Complex.norm_conj ((z:ℂ)-1)).symm

theorem step_bound (h : 0 < m) {z : Circle} (u : 2*theta m ≤ |(z:ℂ).arg|) :
    ‖(first m:ℂ)+1‖ * width m ≤ ‖(z:ℂ)-1‖ := by
  have p := theta_pos h
  have k := Complex.abs_arg_le_pi (z:ℂ)
  have r : ‖(first m:ℂ)+1‖ * width m = ‖(Circle.exp (2*theta m):ℂ)-1‖ := by
    have e : Circle.exp (2*theta m) = (first m)^2 := by
      simpa only [Nat.cast_ofNat,first] using Circle.exp_natCast_mul (theta m) 2
    rw [width,← norm_mul,e,Circle.coe_pow,show ((first m:ℂ)+1)*((first m:ℂ)-1)
      = (first m:ℂ)^2-1 by ring]
  rw [r,chord (by positivity) (u.trans k),chord_arg z]
  exact mul_le_mul_of_nonneg_left (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
    (by linarith) (by linarith)) (by norm_num)

theorem width_formula (h : 0 < m) : (m:ℝ) * width m = π * sinc (theta m/2) := by
  have p := theta_pos h
  have e : (m:ℝ)*theta m = π := mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)
  rw [width,first,chord p.le (theta_le h),sinc_of_ne_zero (by positivity)]
  rw [← mul_div_assoc,eq_div_iff (by positivity)]
  linear_combination sin (theta m/2)*e

theorem theta_tends : Tendsto theta atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat π

theorem first_tends : Tendsto first atTop (𝓝 1) := by
  have e := (Circle.exp.continuous.tendsto _).comp theta_tends
  rw [Circle.exp_zero] at e
  exact e

theorem width_tends : Tendsto width atTop (𝓝 0) := by
  have p := (phase_cont.tendsto (1:Circle)).comp first_tends
  have e := (p.sub (tendsto_const_nhds (x:=(1:ℂ)))).norm
  simp only [Circle.coe_one,sub_self,norm_zero] at e
  exact e

theorem chord_limit : Tendsto (fun m : ℕ => (m:ℝ) * width m) atTop (𝓝 π) := by
  have h := (continuous_sinc.tendsto _).comp (theta_tends.div_const 2)
  have k := h.const_mul π
  rw [zero_div,sinc_zero,mul_one] at k
  apply k.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m p
  exact (width_formula p).symm

end Cyclic

end

section

open Cyclic
namespace Profile
variable {P : ℝ} (Q : Profile P)

theorem band_neg {z : Circle} (h : z ≠ 1) : Q.band z < 0 :=
  lt_of_le_of_ne (Q.band_mem z).2 ((Q.band_zero z).not.mpr h)

/-- The disjunction remains true uniformly in the second phase.
Far from 1 use strict negativity. Near 1 use the factor of four. -/
theorem separate :
    ∀ᶠ y : Circle in 𝓝 1, ∀ z : Circle,
      Q.band z < Q.band y ∨ Q.factor y < Q.factor z * ‖(y:ℂ)+1‖^2 := by
  let R := fun y z : Circle => Q.band z < Q.band y ∨ Q.factor y < Q.factor z * ‖(y:ℂ)+1‖^2
  have h : ∀ z ∈ (univ : Set Circle), ∀ᶠ p : Circle × Circle in 𝓝 (1,z), R p.1 p.2 := by
    intro z _
    by_cases e : z = 1
    · subst z
      have c : Continuous (fun p : Circle × Circle => Q.factor p.2 * ‖(p.1:ℂ)+1‖^2) :=
        (Q.factor_cont.comp continuous_snd).mul
          (((phase_cont.comp continuous_fst).add continuous_const).norm.pow 2)
      have d : Q.factor 1 < Q.factor 1 * ‖((1:Circle):ℂ)+1‖^2 := by
        rw [Circle.coe_one,one_add_one_eq_two, Complex.norm_ofNat]
        linarith [Q.factor_pos 1]
      have f : Continuous (fun p : Circle × Circle => Q.factor p.1) :=
        Q.factor_cont.comp continuous_fst
      exact ((f.continuousAt (x:=(1,1))).eventually_lt c.continuousAt d).mono
        (fun _ k => Or.inr k)
    have f : Continuous (fun p : Circle × Circle => Q.band p.2) := Q.band_cont.comp continuous_snd
    have a : Continuous (fun p : Circle × Circle => Q.band p.1) := Q.band_cont.comp continuous_fst
    have b : Q.band z < Q.band 1 := by rw [Q.band_one]; exact Q.band_neg e
    exact ((f.continuousAt (x:=(1,z))).eventually_lt a.continuousAt b).mono (fun _ k => Or.inl k)
  exact (isCompact_univ.eventually_forall_of_forall_eventually (P:=R) h).mono
    (fun _ a z => a z (mem_univ z))

theorem nearest :
    ∀ᶠ m : ℕ in atTop, ∀ z : Circle, z ^ (2*m) = 1 → z ≠ 1 →
      z = first m ∨ z = (first m)⁻¹ ∨ Q.band z < Q.band (first m) := by
  filter_upwards [eventually_gt_atTop (0:ℕ),first_tends.eventually Q.separate] with m h e
  intro z r a
  rcases alternatives h r with b|b|b|b
  · exact False.elim (a b)
  · exact Or.inl b
  · exact Or.inr (Or.inl b)
  right;right
  rcases e z with u|u
  · exact u
  have d := step_bound h b
  have s := mul_lt_mul_of_pos_right u (sq_pos_of_pos (width_pos h))
  have t := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (width_pos h).le) d 2)
    (Q.factor_pos z).le
  rw [mul_pow,←mul_assoc] at t
  have g := lt_of_lt_of_le s t
  unfold width at g
  rw [Q.factor_eq,Q.factor_eq,neg_lt_neg_iff] at g
  exact g

end Profile

end

section

open Real
namespace Cyclic
variable {m : ℕ} {z : Circle}

theorem angular (h : 0 < m) (r : z^(2*m) = 1) (v : z ≠ 1) : theta m ≤ |(z:ℂ).arg| := by
  obtain ⟨k,e⟩ := angle_grid h r
  have n : k ≠ 0 := by
    intro p
    apply v
    exact Circle.arg_eq_zero.mp (by simp [p,e])
  have u : (1:ℤ) ≤ |k| := by
    have := le_abs_self k
    have := neg_le_abs k
    omega
  have b : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast u
  rw [e,abs_mul,abs_of_pos (theta_pos h)]
  exact le_mul_of_one_le_left (theta_pos h).le b

theorem distance (h : 0 < m) (r : z^(2*m) = 1) (v : z ≠ 1) :
    2/(m:ℝ) ≤ ‖(z:ℂ)-1‖ := by
  have k := Complex.abs_arg_le_pi (z:ℂ)
  have a := angular h r v
  rw [chord_arg]
  calc
    _ = 2*(2/π*(theta m/2)) := by unfold theta;field_simp
    _ ≤ 2*(2/π*(|(z:ℂ).arg|/2)) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.mul_le_sin (by positivity) (by linarith)) (by norm_num)

end Cyclic

namespace Profile
variable {P : ℝ} (Q : Profile P)

/-- A uniform quantitative lower bound, including the first cover. -/
theorem uniform :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 0 < m → ∀ w : ℂ,
      Q.cell.PeriodicMode (2*m) w → w ≠ 0 → c/(m:ℝ)^2 ≤ -w.re := by
  obtain ⟨d,_,p,_,k⟩ := Q.bounds
  refine ⟨min (1/4) (4*d),by positivity,fun m h w e n => ?_⟩
  have m₁ : (1:ℝ) ≤ m := by exact_mod_cast h
  rcases le_or_gt w.re (-(1/4)) with a|a
  · have b : (1:ℝ) ≤ (m:ℝ)^2 := one_le_pow₀ m₁
    exact (div_le_self (by positivity) b).trans ((min_le_left _ _).trans (by linarith))
  obtain ⟨z,r,v⟩ := (Q.cell.floquet w (by omega : 0 < 2*m)).mp e
  have y : z ≠ 1 := by
    intro q
    apply n
    rw [Q.edge v a,q,Q.band_one,Complex.ofReal_zero]
  have l := Cyclic.distance h r y
  calc
    _ ≤ 4*d/(m:ℝ)^2 := div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    _ = d*(2/(m:ℝ))^2 := by ring
    _ ≤ d*‖(z:ℂ)-1‖^2 := by gcongr
    _ ≤ -Q.band z := (k z).1
    _ ≤ -w.re := neg_le_neg (Q.edge_le v)

end Profile

end

section

open Real Cyclic
namespace Profile
variable {P : ℝ} (Q : Profile P) (m : ℕ)

/-- Real parts of the nonzero classical periodic eigenvalues, on m covers. -/
def rates : Set ℝ := {r | ∃ w : ℂ, Q.cell.PeriodicMode (2*m) w ∧ w ≠ 0 ∧ w.re = r}

def gap : ℝ := -sSup (Q.rates m)

theorem rates_nonempty : (Q.rates m).Nonempty :=
  ⟨_,_,Q.nonempty m,by norm_num,rfl⟩

theorem gap_lower : ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 0 < m → c/(m:ℝ)^2 ≤ Q.gap m := by
  obtain ⟨c,p,k⟩ := Q.uniform
  refine ⟨c,p,fun n h => ?_⟩
  rw [gap,le_neg]
  apply csSup_le (Q.rates_nonempty n)
  rintro _ ⟨w,u,v,rfl⟩
  exact le_neg.mp (k n h w u v)

theorem gap_pos (h : 0 < m) : 0 < Q.gap m := by
  obtain ⟨c,p,k⟩ := Q.gap_lower
  exact lt_of_lt_of_le (by positivity) (k m h)

/-- For large covers the nearest pair of phases actually attains
the nonzero spectral edge. -/
theorem maximum :
    ∀ᶠ m : ℕ in atTop, IsGreatest (Q.rates m) (Q.band (first m)) := by
  filter_upwards [eventually_gt_atTop (0:ℕ),first_tends.eventually Q.active,
    first_tends.eventually Q.near_mode,Q.nearest] with n h b v a
  constructor
  · refine ⟨_,v.repeat (first_root h),?_,Complex.ofReal_re _⟩
    exact Complex.ofReal_ne_zero.mpr (Q.band_neg (first_ne h)).ne
  · rintro _ ⟨w,s,u,rfl⟩
    rcases le_or_gt w.re (-(1/4)) with t|t
    · exact t.trans b.le
    obtain ⟨z,r,e⟩ := (Q.cell.floquet w (by omega : 0 < 2*n)).mp s
    have l : z ≠ 1 := by
      intro d
      apply u
      rw [Q.edge e t,d,Q.band_one,Complex.ofReal_zero]
    apply (Q.edge_le e).trans
    rcases a z r l with g|g|g
    · rw [g]
    · rw [g,Q.band_inv]
    · exact g.le

theorem gap_formula :
    ∀ᶠ m : ℕ in atTop, Q.gap m = Q.factor (first m) * width m ^ 2 := by
  filter_upwards [Q.maximum] with n h
  rw [gap,h.csSup_eq,width,Q.factor_eq]

theorem sharp :
    Tendsto (fun m : ℕ => (m:ℝ)^2 * Q.gap m) atTop (𝓝 (π^2 * Q.diffusion)) := by
  have p := (chord_limit.pow 2).mul ((Q.factor_cont.tendsto _).comp first_tends)
  rw [Q.factor_one] at p
  apply p.congr'
  filter_upwards [Q.gap_formula] with n e
  simp only [Function.comp_apply,e]
  ring

end Profile

end

end LemniscateSpectrum
