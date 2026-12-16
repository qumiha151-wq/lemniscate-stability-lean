import Migration.Focus.Oscillator

/-! Periodic real modes of the tangential heat equation. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Focus
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

open Real

theorem per_derivative {f g : ℝ → ℝ} (d : ∀ x, HasDerivAt f (g x) x)
    (p : Function.Periodic f T) : Function.Periodic g T := by
  intro x
  have a : HasDerivAt (fun y => f (y+T)) (g (x+T)) x := by
    apply ((d (x+T)).comp x ((hasDerivAt_id' x).add_const T)).congr_deriv
    ring
  simp only [p _] at a
  exact a.unique (d x)

structure Heat (p q : ℝ → ℝ) (k : ℝ) : Prop where
  dp : ∀ x, HasDerivAt p (q x) x
  dq : ∀ x, HasDerivAt q (-k*p x) x
  per : Function.Periodic p T

namespace Heat
variable {p q : ℝ → ℝ} {k : ℝ} (f : Heat p q k)
include f

theorem balance : mass q=k*mass p := by
  have a : Continuous p := continuous_iff_continuousAt.mpr fun _ => (f.dp _).continuousAt
  have b : Continuous q := continuous_iff_continuousAt.mpr fun _ => (f.dq _).continuousAt
  have c : Continuous (fun x => q x^2) := b.pow 2
  have d : Continuous (fun x => k*p x^2) := continuous_const.mul (a.pow 2)
  have j : Function.Periodic (fun x => p x*q x) T :=
    fun x => by simp only [f.per x,per_derivative f.dp f.per x]
  have h (x : ℝ) : HasDerivAt (fun t => p t*q t) (q x^2-k*p x^2) x := by
    apply ((f.dp x).mul (f.dq x)).congr_deriv;ring
  have l := mean_deriv_zero j h (c.sub d)
  rw [mean_sub c d,mean_scale,sub_eq_zero] at l
  exact l

theorem propagation {w : ℝ} (r : w^2=k) (x s : ℝ) :
    w*p x=w*cos (w*(x-s))*p s+sin (w*(x-s))*q s := by
  let j := fun t => w*cos (w*(x-t))*p t+sin (w*(x-t))*q t
  have d (t : ℝ) : HasDerivAt j 0 t := by
    have h := ((hasDerivAt_id' t).const_sub x).const_mul w
    apply ((((h.cos.const_mul w).mul (f.dp t))).add (h.sin.mul (f.dq t))).congr_deriv
    linear_combination sin (w*(x-t))*p t*r
  have e := is_const_of_deriv_eq_zero (f:=j) (fun t => (d t).differentiableAt)
    (fun t => (d t).deriv) x s
  simpa only [j,sub_self,mul_zero,cos_zero,mul_one,sin_zero,zero_mul,add_zero] using e

theorem quantized (m : ∃ x, p x≠0) (z : k≠0) :
    ∃ n : ℤ, (0:ℝ)<n ∧ (n:ℝ)^2=k := by
  obtain ⟨x,l⟩ := m
  have a : 0<mass p := mean_sq_pos
    (continuous_iff_continuousAt.mpr fun _ => (f.dp _).continuousAt) f.per l
  have b := mass_nn q
  rw [f.balance] at b
  have i : 0<k := lt_of_le_of_ne (nonneg_of_mul_nonneg_left b a) z.symm
  let w := √k
  have r : w^2=k := sq_sqrt i.le
  have wp : 0<w := sqrt_pos.2 i
  have u := f.propagation r (x+T) x
  have v := f.propagation r (x-T) x
  rw [f.per x,add_sub_cancel_left] at u
  rw [show p (x-T)=p x by simpa only [sub_add_cancel] using (f.per (x-T)).symm,
    show x-T-x= -T by ring,mul_neg,cos_neg,sin_neg] at v
  have e : cos (w*T)=1 := by
    apply mul_left_cancel₀ (mul_ne_zero wp.ne' l)
    linarith
  obtain ⟨n,y⟩ := (cos_eq_one_iff _).mp e
  have s : (n:ℝ)=w := mul_right_cancel₀ tpos.ne' y
  exact ⟨n,by rwa [s],by rwa [s]⟩

theorem small (m : ∃ x, p x≠0) (z : k≠0) (j : k<4) : k=1 := by
  obtain ⟨n,a,b⟩ := f.quantized m z
  have v : (n:ℝ)<2 := by nlinarith
  have i : 0<n := by exact_mod_cast a
  have o : n<2 := by exact_mod_cast v
  have u : n=1 := by omega
  subst n;norm_num at b; exact b.symm

theorem translation (e : k=1) (x : ℝ) : p x=cos x*p 0+sin x*q 0 := by
  have d := f.propagation (w:=1) (by rw [e,one_pow]) x 0
  simpa only [sub_zero,one_mul] using d
end Heat

end

end MigrationGeometry.Focus
