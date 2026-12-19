import SolitonClassification.Limits.EllipseTurns

/-! # A full revolution has no interior returns -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem Ellipse.angular_c {Y W : ℝ → ℂ} (e : Ellipse Y W) (c : Continuous W) :
    Continuous (angular W) :=
  continuous_const.div c.norm.sqrt (fun x => (radius_pos (e.2.2.2.2.2.2 x).1).ne')

theorem Ellipse.same_angle {Y W : ℝ → ℂ} (e : Ellipse Y W) {s t : ℝ}
    (h : Y t=Y s) : cos (angleFrom W 0 t-angleFrom W 0 s)=1 := by
  let A := Y 0
  let B := companion W 0
  have a : A≠0 := norm_pos_iff.mp e.1
  have b : B≠0 := norm_ne_zero_iff.mp
    (by rw [show ‖B‖=3*omega0 from e.2.2.1];have := omega0_pos;positivity)
  have k : inner ℝ B A=0 := e.2.2.2.1
  have m : inner ℝ A B=0 := (real_inner_comm B A).trans k
  have j (x : ℝ) : Y x=cos (angleFrom W 0 x) • A+sin (angleFrom W 0 x) • B := by
    rw [(e.2.2.2.2.2.2 x).2.1,Complex.real_smul,Complex.real_smul]
    unfold A B;ring
  rw [j t,j s] at h
  have p := congrArg (fun z => inner ℝ z A) h
  have q := congrArg (fun z => inner ℝ z B) h
  simp only [inner_add_left,real_inner_smul_left,k,m,mul_zero,add_zero,zero_add,
    real_inner_self_eq_norm_sq] at p q
  rw [cos_sub,mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr a)) p,
    mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr b)) q]
  linarith [sin_sq_add_cos_sq (angleFrom W 0 s)]

theorem ClosedTrace.simple_ellipse {Y W : ℝ → ℂ} {L s t : ℝ}
    (a : ClosedTrace Y W L) (e : Ellipse Y W) (k : angleFrom W 0 L=2*π)
    (l : s<t) (b : t<s+L) : Y t≠Y s := by
  have p : Function.Periodic (angular W) L := by
    intro x
    simp only [angular,radius,a.wp x]
  have i := e.angular_c a.wc
  have r : angleFrom W 0 (s+L)=angleFrom W 0 s+2*π := by
    rw [←k,angleFrom,angleFrom,angleFrom,←intervalIntegral.integral_add_adjacent_intervals
      (i.intervalIntegrable (μ:=volume) 0 s) (i.intervalIntegrable _ _),
      p.intervalIntegral_add_eq s 0,zero_add]
  intro h
  obtain ⟨n,j⟩ := (Real.cos_eq_one_iff _).mp (e.same_angle h)
  have g := e.2.2.2.2.1 l
  have u := e.2.2.2.2.1 b
  have v : 0<(n:ℝ) := pos_of_mul_pos_left (by rw [j];linarith : 0<(n:ℝ)*(2*π))
    (by positivity)
  have w : 1≤n := by have h' : 0<n := by exact_mod_cast v
                     omega
  linarith [mul_le_mul_of_nonneg_right (show (1:ℝ)≤n by exact_mod_cast w)
    (show 0≤2*π by positivity)]

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.ClosedTrace.simple_ellipse
