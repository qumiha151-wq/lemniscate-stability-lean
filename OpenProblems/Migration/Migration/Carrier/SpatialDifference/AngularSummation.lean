import Migration.Carrier.SpatialDifference.SampledCutoff

/-! # Summation by parts for both finite and infinite angular Fourier series -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace SpatialDifference

section
variable {m i j h k : ℕ} {x A B C D : ℝ} {f g : ℕ → ℂ} {z : ℂ}

def series (f : ℕ → ℂ) (z : ℂ) := ∑' i, z^i * f i

theorem summable_rotated (a : Summable f) (b : ‖z‖=1) :
    Summable (fun i => z^i * f i) :=
  a.norm.of_norm_bounded fun i => by simp [norm_pow,b]

theorem summable_diff (a : Summable f) : Summable (diff 1 f) := by
  unfold diff shift
  simpa only [Complex.ofReal_one,one_mul] using
    ((summable_nat_add_iff 1).mpr a).sub a

theorem summable_iter (a : Summable f) (m : ℕ) : Summable ((diff 1)^[m] f) := by
  induction m with
  | zero => exact a
  | succ m ih => rw [Function.iterate_succ_apply']; exact summable_diff ih

theorem series_norm (a : Summable f) (b : ‖z‖=1) : ‖series f z‖ ≤ ∑' i, ‖f i‖ := by
  apply (norm_tsum_le_tsum_norm (summable_rotated a b).norm).trans
  simp only [norm_mul,norm_pow,b,one_pow,one_mul,le_refl]

theorem series_step (a : Summable f) (b : ‖z‖=1) :
    (1-z) * series f z = f 0 + z * series (diff 1 f) z := by
  have s := summable_rotated a b
  have d := summable_rotated ((summable_nat_add_iff 1).mpr a) b
  have u : series f z = f 0 + z * series (shift f) z := by
    unfold series
    rw [s.tsum_eq_zero_add]
    simp only [pow_zero,one_mul,pow_succ',mul_assoc,tsum_mul_left,shift]
  have v : series (diff 1 f) z = series (shift f) z - series f z := by
    simp only [series,diff,shift,Complex.ofReal_one,one_mul,mul_sub,d.tsum_sub s]
  rw [v]
  linear_combination u

theorem cancellation (m : ℕ) (a : Summable f) (b : ‖z‖=1) (p : 0≤A)
    (h : ∀ j<m, ‖(diff 1)^[j] f 0‖ ≤ A) :
    ‖1-z‖^m * ‖series f z‖ ≤ 2^m*A + ∑' i, ‖(diff 1)^[m] f i‖ := by
  induction m generalizing f with
  | zero =>
    rw [pow_zero,pow_zero,one_mul,one_mul]
    exact (series_norm a b).trans (le_add_of_nonneg_left p)
  | succ m ih =>
    have u := ih (summable_diff a) (fun j w => by
      rw [←Function.iterate_succ_apply]; exact h (j+1) (by omega))
    have t : ‖1-z‖≤2 := by simpa [b,one_add_one_eq_two] using norm_sub_le (1:ℂ) z
    have v : ‖f 0‖≤A := h 0 (by omega)
    rw [pow_succ,mul_assoc,←norm_mul,series_step a b,Function.iterate_succ_apply]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity : 0≤‖1-z‖^m)).trans
    rw [mul_add,norm_mul,b,one_mul,pow_succ,show (2:ℝ)^m*2*A=2^m*A+2^m*A by ring,add_assoc]
    exact add_le_add (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) t _) v
      (norm_nonneg _) (by positivity)) u

end

/-! ## Angular localization for both sine and cosine waves of common frequency spacing -/

section
variable {m i j h k : ℕ} {x A B C D : ℝ} {f g : ℕ → ℂ} {z : ℂ}

def phase (x : ℝ) : ℂ := Complex.exp (x*Complex.I)

theorem phase_norm (x : ℝ) : ‖phase x‖=1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_gap (q : ℝ) : ‖1-phase (2*q)‖ = 2*|sin q| := by
  have l : 1-phase (2*q) = phase q * (phase (-q)-phase q) := by
    rw [mul_sub,phase,phase,phase,←Complex.exp_add,←Complex.exp_add]
    push_cast
    ring_nf
    simp
    ring
  have v : phase (-q) - phase q = -2 * (sin q:ℂ) * Complex.I := by
    simp only [phase,Complex.exp_mul_I,Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg,
      Complex.ofReal_sin]
    ring
  rw [l,v,norm_mul,phase_norm,norm_mul,norm_mul,norm_neg,Complex.norm_I,Complex.norm_real,
    Real.norm_eq_abs]
  simp

theorem phase_cos (q : ℝ) : phase q + phase (-q) = 2*(cos q:ℂ) := by
  simp only [phase,Complex.exp_mul_I,Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg,
    Complex.ofReal_cos]
  ring

theorem phase_freq (u q : ℝ) (i : ℕ) :
    phase (u+2*i*q) = phase u * phase (2*q)^i := by
  rw [phase,phase,phase,←Complex.exp_nat_mul,←Complex.exp_add]
  push_cast
  ring_nf

theorem phase_series (a : Summable f) (q u : ℝ) :
    2*(∑' i, ↑(cos (u+2*(i:ℝ)*q))*f i) =
      phase u * series f (phase (2*q)) + phase (-u) * series f (phase (2*(-q))) := by
  have b (v y : ℝ) := (summable_rotated a (phase_norm (2*y))).mul_left (phase v)
  rw [series,series,←tsum_mul_left,←tsum_mul_left,←tsum_mul_left,←(b u q).tsum_add (b (-u) (-q))]
  apply tsum_congr
  intro i
  rw [←mul_assoc,←phase_cos,add_mul,←mul_assoc (phase u),←mul_assoc (phase (-u)),
    ←phase_freq,←phase_freq,show -u+2*(i:ℝ)*(-q)=-(u+2*(i:ℝ)*q) by ring]

theorem cosine_bound (m : ℕ) (a : Summable f) (p : 0≤A)
    (h : ∀ j<m, ‖(diff 1)^[j] f 0‖ ≤ A) (q u : ℝ) :
    (2*|sin q|)^m * ‖∑' i, ↑(cos (u+2*(i:ℝ)*q))*f i‖ ≤
      2^m*A + ∑' i, ‖(diff 1)^[m] f i‖ := by
  have v (y : ℝ) := cancellation m a (phase_norm (2*y)) p h
  have d := v q
  have e := v (-q)
  rw [phase_gap] at d e
  rw [sin_neg,abs_neg] at e
  have r := norm_add_le (phase u * series f (phase (2*q)))
    (phase (-u) * series f (phase (2*(-q))))
  rw [←phase_series a q u,norm_mul,norm_mul,norm_mul,phase_norm,phase_norm] at r
  rw [show ‖(2:ℂ)‖=2 by norm_num,one_mul,one_mul] at r
  linarith only [mul_le_mul_of_nonneg_left r (by positivity : 0≤(2*|sin q|)^m),d,e]

end

/-! ## Translated local estimates and exact finite support including endpoint terms -/

section
variable {m i j h k : ℕ} {x A B C D : ℝ} {f g : ℕ → ℂ} {z : ℂ}

theorem iter_translate (f : ℕ → ℂ) (i j a : ℕ) :
    (diff 1)^[j] (fun b => f (i+b)) a = (diff 1)^[j] f (i+a) := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih =>
    simp only [Function.iterate_succ_apply',diff,shift,ih,Nat.add_assoc]

theorem translated_bound (p : 0≤x) (v : Jet m x A (fun b => f (i+b))) (h : j≤m) :
    x^j * ‖(diff 1)^[j] f i‖ ≤ A := by
  simpa only [iter_translate,Nat.add_zero] using
    v.extract p (i:=0) (j:=j) (by omega)

theorem zero_tail (b : ∀ i : ℕ, m ≤ i → f i = 0) (j : ℕ) (h : m ≤ i) :
    (diff 1)^[j] f i = 0 := by
  induction j generalizing i with
  | zero => exact b i h
  | succ j ih =>
    rw [Function.iterate_succ_apply',diff,shift,ih (by omega),ih h,sub_zero,mul_zero]

theorem finite_waves (b : ∀ i : ℕ, m ≤ i → f i = 0) (p : 0≤A)
    (v : ∀ j<h, ‖(diff 1)^[j] f 0‖ ≤ A)
    (w : ∀ i<m, ‖(diff 1)^[h] f i‖ ≤ B) (q u : ℝ) :
    (2*|sin q|)^h * ‖∑ i∈Finset.range m, ↑(cos (u+2*(i:ℝ)*q))*f i‖ ≤
      2^h*A + m*B := by
  have z (i : ℕ) (a : i∉Finset.range m) := b i (Nat.le_of_not_gt (mt Finset.mem_range.mpr a))
  have e := cosine_bound h (summable_of_ne_finset_zero z) p v q u
  rw [tsum_eq_sum (s:=Finset.range m) (fun i a => by rw [z i a,mul_zero]),
    tsum_eq_sum (s:=Finset.range m) (fun i a => by
      rw [zero_tail b h (Nat.le_of_not_gt (mt Finset.mem_range.mpr a)),norm_zero])] at e
  apply e.trans
  apply add_le_add le_rfl
  simpa using Finset.sum_le_sum (s:=Finset.range m) (fun i a => w i (Finset.mem_range.mp a))

end

end SpatialDifference

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.SpatialDifference.series_step
#print axioms MigrationGeometry.Carrier.SpatialDifference.cancellation
#print axioms MigrationGeometry.Carrier.SpatialDifference.cosine_bound
#print axioms MigrationGeometry.Carrier.SpatialDifference.phase_gap
#print axioms MigrationGeometry.Carrier.SpatialDifference.finite_waves
#print axioms MigrationGeometry.Carrier.SpatialDifference.translated_bound
