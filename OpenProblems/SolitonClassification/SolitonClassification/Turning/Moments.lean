import SolitonClassification.Turning.Kernels

/-! # The first moment of the comparison wave -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Paired
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Turning

theorem sin_floor {x : ℝ} (p : 0 ≤ x) : x-x^3/6 ≤ sin x := by
  let f (t : ℝ) := sin t-t+t^3/6
  have d (t : ℝ) : HasDerivAt f (cos t-1+t^2/2) t := by
    have i := hasDerivAt_id' t
    apply (((hasDerivAt_sin t).sub i).add ((i.pow 3).div_const 6)).congr_deriv
    push_cast;ring
  have h := rises (g:=fun t => cos t-1+t^2/2) p d
    (fun t _ => by linarith only [one_sub_sq_div_two_le_cos (x:=t)])
  unfold f at h
  rw [sin_zero] at h
  linarith only [h]

def gain (x : ℝ) := sin x-x*cos x

theorem gain_floor {x : ℝ} (p : 0 ≤ x) : x^3/3-x^5/30 ≤ gain x := by
  let f (t : ℝ) := gain t-t^3/3+t^5/30
  have d (t : ℝ) : HasDerivAt f (t*(sin t-(t-t^3/6))) t := by
    have i := hasDerivAt_id' t
    apply ((((hasDerivAt_sin t).sub (i.mul (hasDerivAt_cos t))).sub
      ((i.pow 3).div_const 3)).add ((i.pow 5).div_const 30)).congr_deriv
    push_cast;ring
  have h := rises (g:=fun t => t*(sin t-(t-t^3/6))) p d
    (fun t ht => mul_nonneg ht.1 (sub_nonneg.mpr (sin_floor ht.1)))
  unfold f at h
  rw [show gain 0=0 by simp [gain]] at h
  linarith only [h]

theorem gain_bound {x : ℝ} (p : 0 ≤ x) : |gain x| ≤ 1+x := by
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg p]
  exact add_le_add (abs_sin_le_one _) (mul_le_of_le_one_right p (abs_cos_le_one _))

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

theorem gain_main : 11.08 ≤ 12*2.36974*gain 1.1 := by
  linarith only [gain_floor (x:=1.1) (by norm_num)]

theorem gain_next : 1 ≤ 12*0.28224*gain 3.3/9 ∧ 12*0.28224*gain 3.3/9 ≤ 1.25 := by
  let x : ℝ := 3.3-π
  have n : 0 ≤ x := by unfold x;linarith [pi_lt_d2]
  have u : x ≤ 0.16 := by unfold x;linarith [pi_gt_d2]
  have ss := sin_nonneg_of_nonneg_of_le_pi n (by linarith [pi_gt_three])
  have p := pow_le_pow_left₀ n u 2
  have j : gain 3.3 = -sin x+3.3*cos x := by
    unfold gain
    rw [show (3.3:ℝ)=x+π by unfold x;ring,sin_add_pi,cos_add_pi];ring
  rw [j]
  constructor <;> linarith only [u,p,ss,sin_le n,cos_le_one x,one_sub_sq_div_two_le_cos (x:=x)]

theorem gain_high (s : ℝ) :
    -0.105 ≤ 12*0.0304*gain 5.5/25*co 5 s-12*0.00336*gain 7.7/49*co 7 s := by
  have p := mul_le_mul (gain_bound (x:=5.5) (by norm_num)) (co_b 5 s)
    (abs_nonneg _) (by norm_num)
  have q := mul_le_mul (gain_bound (x:=7.7) (by norm_num)) (co_b 7 s)
    (abs_nonneg _) (by norm_num)
  rw [←abs_mul,abs_le] at p q
  linarith

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

theorem third_chord {c : ℝ} (l : 0.848 ≤ c) (r : c ≤ 1) :
    4*c^3-3*c ≤ 7.24*c-6.24 := by
  have p : 1.56 ≤ c*(1+c) := by linarith only [sq_nonneg (c-0.848),l]
  linarith only [mul_le_mul_of_nonneg_right p (sub_nonneg.mpr r)]

theorem gain_low (s : ℝ) (p : |s| ≤ 0.55) :
    9.49 ≤ 12*2.36974*gain 1.1*co 1 s-12*0.28224*gain 3.3/9*co 3 s := by
  have l : 0.848 ≤ cos s := by
    have v := pow_le_pow_left₀ (abs_nonneg s) p 2
    rw [sq_abs] at v
    linarith only [v,one_sub_sq_div_two_le_cos (x:=s)]
  have r := cos_le_one s
  have u : co 3 s ≤ 7.24*cos s-6.24 := by
    unfold co;push_cast;rw [cos_three_mul];exact third_chord l r
  let b := 12*0.28224*gain 3.3/9
  have bn : 1 ≤ b := gain_next.1
  have bi : b ≤ 1.25 := gain_next.2
  have t := mul_le_mul_of_nonneg_left u (show 0 ≤ b by linarith)
  have i := mul_nonneg (show 0 ≤ 11.08-7.24*b by linarith) (sub_nonneg.mpr l)
  rw [co_one]
  change _ ≤ _-b*co 3 s
  linarith only [t,i,bn,mul_le_mul_of_nonneg_right gain_main (show 0 ≤ cos s by linarith only [l])]

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

theorem gain_d (n : ℤ) (t : ℝ) :
    HasDerivAt (fun x => gain (n*x)) ((n:ℝ)^2*t*si n t) t := by
  have i := (hasDerivAt_id' t).const_mul (n:ℝ)
  apply (i.sin.sub (i.mul i.cos)).congr_deriv
  unfold si;ring

def basis (n : ℤ) (s t : ℝ) :=
  12*gain (n*t)/(n:ℝ)^2*co n s

theorem basis_d (n : ℤ) (p : n ≠ 0) (s t : ℝ) :
    HasDerivAt (basis n s) (six t*(si n (s+t)+(-1)*si n (s-t))) t := by
  apply ((((gain_d n t).const_mul 12).div_const ((n:ℝ)^2)).mul_const (co n s)).congr_deriv
  unfold six si co
  rw [mul_add (n:ℝ),mul_sub (n:ℝ),sin_add,sin_sub]
  field_simp [Int.cast_ne_zero.mpr p]
  ring

theorem basis_zero (n : ℤ) (s : ℝ) : basis n s 0=0 := by simp [basis,gain]

def combo (s t : ℝ) := 2.36974*basis 1 s t+(-0.28224)*basis 3 s t+
  0.0304*basis 5 s t+(-0.00336)*basis 7 s t

theorem combo_d (s t : ℝ) :
    HasDerivAt (combo s) (six t*(wave (s+t)+(-1)*wave (s-t))) t := by
  have p := ((basis_d 1 (by decide) s t).const_mul 2.36974).add
    ((basis_d 3 (by decide) s t).const_mul (-0.28224))
  apply ((p.add ((basis_d 5 (by decide) s t).const_mul 0.0304)).add
    ((basis_d 7 (by decide) s t).const_mul (-0.00336))).congr_deriv
  unfold wave;ring

end ClosedSimilarity.Turning

namespace ClosedSimilarity.Turning

theorem sample_wave (s : ℝ) :
    sample 1.1 (-1) six wave s =
    (12*2.36974*gain 1.1*co 1 s-12*0.28224*gain 3.3/9*co 3 s)+
    (12*0.0304*gain 5.5/25*co 5 s-12*0.00336*gain 7.7/49*co 7 s) := by
  have e : combo s 0=0 := by simp [combo,basis_zero]
  unfold sample
  rw [primitive (g:=fun t => six t*(wave (s+t)+(-1)*wave (s-t))) (combo_d s)
    (by fun_prop),e,sub_zero]
  unfold combo basis
  norm_num
  ring

theorem Near.long_lower {k v a : ℝ → ℝ} (z : Near k v a) (s : ℝ) (p : |s| ≤ 0.55) :
    6.68 ≤ sample 1.1 (-1) six k s := by
  have i := (abs_le.mp (z.long_sample s)).1
  rw [sample_wave] at i
  linarith only [i,gain_low s p,gain_high s]

end ClosedSimilarity.Turning

#print axioms ClosedSimilarity.Turning.sin_floor
#print axioms ClosedSimilarity.Turning.gain_floor
#print axioms ClosedSimilarity.Turning.gain_bound
#print axioms ClosedSimilarity.Turning.gain_main
#print axioms ClosedSimilarity.Turning.gain_next
#print axioms ClosedSimilarity.Turning.gain_high
#print axioms ClosedSimilarity.Turning.third_chord
#print axioms ClosedSimilarity.Turning.gain_low
#print axioms ClosedSimilarity.Turning.basis_d
#print axioms ClosedSimilarity.Turning.combo_d
#print axioms ClosedSimilarity.Turning.sample_wave
#print axioms ClosedSimilarity.Turning.Near.long_lower
