import Migration.Density.Stretch

/-! Recovering the original height and slope at their extrema. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Density
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

namespace Crest

theorem split (k c s : ℝ) (Y Z : ℂ) (h : 2*(conj Y*Z).re=0) :
    ‖(k:ℂ)*c*Y+(s:ℂ)*Z‖^2=(k*c)^2*‖Y‖^2+s^2*‖Z‖^2 := by
  simp [Complex.mul_re,Complex.mul_im,Complex.sq_norm,Complex.normSq_apply] at h ⊢
  linear_combination 2*k*c*s*h

open Real in
theorem sine (q : ℝ) (Y : ℂ) : ‖si q * Y‖^2 = (sin q)^2*‖Y‖^2 := by
  rw [si,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

open Real in
theorem crest {P μ k A H : ℝ} {Y Z : ℝ → ℂ} (per : Function.Periodic Y P)
    (hp : P≠0) (d : ∀ x, HasDerivAt Y (Z x) x) (hm : 1≤μ) (hA : 0≤A) (hk : 1≤k)
    (test : ∀ x, A*(μ^2*‖si x*Y x‖^2 + ‖(k:ℂ)*co x*Y x+si x*Z x‖^2)
      ≤ H*(1+(μ*sin x)^2)) : ∀ x, A*‖Y x‖^2 ≤ 2*H := by
  obtain ⟨t,et,mt⟩ := TwoExtrema.top
    (f := fun x => ‖Y x‖^2) (g := fun x => 2*(conj (Y x)*Z x).re)
    (fun x => by simp only [per x]) hp (fun x => Oscillator.square_d (d x))
  have a := test t
  rw [sine t,co,si,split k (cos t) (sin t) _ _ et] at a
  have m : 1+(μ*sin t)^2 ≤ 2*(μ^2*sin t^2+(k*cos t)^2) := by
    nlinarith [sin_sq_add_cos_sq t,
      mul_le_mul_of_nonneg_right (show 1≤μ^2 by nlinarith) (sq_nonneg (sin t)),
      mul_le_mul_of_nonneg_right (show 1≤k^2 by nlinarith) (sq_nonneg (cos t)),sq_nonneg (cos t)]
  intro x
  refine (mul_le_mul_of_nonneg_left (mt x) hA).trans ?_
  apply le_of_mul_le_mul_right _ (show 0<1+(μ*sin t)^2 by positivity)
  linarith [mul_le_mul_of_nonneg_right m (show 0≤A*‖Y t‖^2 by positivity),
    show 0≤A*(sin t)^2*‖Z t‖^2 by positivity]
end Crest

end

section

theorem two_squares (a b : ℂ) : ‖a+b‖^2≤2*(‖a‖^2+‖b‖^2) := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  nlinarith [sq_nonneg (‖a‖-‖b‖)]

theorem diff_squares (a b : ℂ) : ‖a-b‖^2≤2*(‖a‖^2+‖b‖^2) := by
  simpa only [sub_eq_add_neg,norm_neg] using two_squares a (-b)

namespace Phase
open Real
variable (o : Phase) {μ N : ℝ}

theorem remove (q : ℝ) : si q*o.y q=o.u q-o.u 0 := by
  simp [u,si]

theorem recover (q : ℝ) : (2:ℂ)*co q*o.z q+
    si q*(2*o.d*o.r q+o.G q-(o.om+1)*o.y q) = o.force q+si q*o.y q := by
  have d := (o.dv q).unique (((dco q).mul (o.dy q)).add ((dsi q).mul (o.dz q)))
  rw [d]
  ring

theorem remove_sq (hn : 0≤N)
    (e : ∀ q, μ^4*‖o.u q‖^2+μ^2*‖o.v q‖^2 ≤ N*(1+(μ*sin q)^2)) :
    ∀ q, μ^4*‖si q*o.y q‖^2 ≤ 4*N*(1+(μ*sin q)^2) := by
  intro q
  rw [o.remove q]
  have z : μ^4*‖o.u 0‖^2 ≤ N := by
    have h := e 0
    simp only [Real.sin_zero,mul_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,add_zero,mul_one] at h
    linarith [show 0≤μ^2*‖o.v 0‖^2 by positivity]
  linarith [mul_le_mul_of_nonneg_left (diff_squares (o.u q) (o.u 0))
    (by positivity : 0≤μ^4),e q,show 0≤μ^2*‖o.v q‖^2 by positivity,
    show 0≤N*(μ*sin q)^2 by positivity]

theorem restore_y (hm : 1≤μ) (hn : 0≤N) (py : Function.Periodic o.y (2*π))
    (e : ∀ q, μ^4*‖o.u q‖^2+μ^2*‖o.v q‖^2 ≤ N*(1+(μ*sin q)^2)) :
    ∀ x, μ^2*‖o.y x‖^2 ≤ 10*N := by
  have c := Crest.crest py (by positivity) o.dy hm (sq_nonneg μ) le_rfl
    (H:=5*N) (fun q => by
      rw [Complex.ofReal_one,one_mul]
      have h := e q
      unfold v at h
      linarith [o.remove_sq hn e q, show 0≤μ^4*‖o.u q‖^2 by positivity])
  intro x
  linarith [c x]
end Phase

end

section

namespace Phase
open Real
variable (o : Phase) {μ N : ℝ}

theorem restore_z (hm : 1≤μ) (hn : 0≤N)
    (py : Function.Periodic o.y (2*π)) (pz : Function.Periodic o.z (2*π))
    (e : ∀ q, μ^4*‖o.u q‖^2+μ^2*‖o.v q‖^2 ≤ N*(1+(μ*sin q)^2))
    (f : ∀ q, ‖o.force q‖^2 ≤ N*(1+(μ*sin q)^2)) :
    ∀ x, ‖o.z x‖^2 ≤ 64*N := by
  have a (q : ℝ) : μ^2*‖si q*o.z q‖^2 ≤ 22*N*(1+(μ*sin q)^2) := by
    have v : si q*o.z q = o.v q-co q*o.y q := by unfold v;ring
    rw [v]
    have s := diff_squares (o.v q) (co q*o.y q)
    have b : ‖co q*o.y q‖^2 ≤ ‖o.y q‖^2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [norm_mul,co,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one q)
    linarith [mul_le_mul_of_nonneg_left s (sq_nonneg μ),
      mul_le_mul_of_nonneg_left b (sq_nonneg μ), e q, o.restore_y hm hn py e q,
      show 0≤μ^4*‖o.u q‖^2 by positivity,show 0≤N*(μ*sin q)^2 by positivity]
  have b (q : ℝ) : ‖o.force q+si q*o.y q‖^2 ≤ 10*N*(1+(μ*sin q)^2) := by
    have j := one_le_pow₀ hm (n:=4)
    linarith [two_squares (o.force q) (si q*o.y q),f q,
      o.remove_sq hn e q,le_mul_of_one_le_left (sq_nonneg ‖si q*o.y q‖) j]
  have c := Crest.crest pz (by positivity) (Z:=fun x => 2*o.d*o.r x+o.G x-(o.om+1)*o.y x)
    o.dz hm (A:=1) zero_le_one (k:=2) one_le_two (H:=32*N) (fun q => by
      rw [Complex.ofReal_ofNat,o.recover q]
      linarith [a q,b q])
  intro x
  linarith [c x]
end Phase

end

end MigrationGeometry.Density
