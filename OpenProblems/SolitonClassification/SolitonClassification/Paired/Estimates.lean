import SolitonClassification.Paired.Angle

/-! # Two scalar estimates for the integrated error -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
open ClosedSimilarity.Endpoint
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Paired

variable {a ω₀ t : ℝ} (b : Band a ω₀)
include b

omit b in
theorem length_cap {L B : ℝ} (p : 0 < L) (u : L*B ≤ 36*π)
    (sq : 2*L^2 ≤ B^2) (j : 0 ≤ B) : L ≤ 9 := by
  by_contra! h
  have m : 12.7 ≤ B := by nlinarith
  linarith [mul_le_mul h.le m (by norm_num) p.le,pi_lt_d2]

theorem moment_floor {L B Y : ℝ} (p : 0 < L) (u : L*B ≤ 36*π)
    (v : (4*ω₀)^2 ≤ L*Y) : 0.25*B ≤ Y := by
  apply le_of_mul_le_mul_left _ p
  linarith only [v,u,b.eq,b.base.X_range,pi_lt_d2]

theorem force_moment {Z B J I : ℝ} (zp : 0 < Z)
    (v : (4*ω₀)^3 ≤ Z^2*J) (sq : I^2 ≤ B/2*Z) (i : I=d a/2*J) :
    2048*d a^2*ω₀^6 ≤ B*Z^5 := by
  have w := b.pos
  have r := pow_le_pow_left₀ (show (0:ℝ) ≤ (4*ω₀)^3 by positivity) v 2
  rw [i] at sq
  linarith only [mul_le_mul_of_nonneg_left r (sq_nonneg (d a)),
    mul_le_mul_of_nonneg_left sq (pow_nonneg zp.le 4)]

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

variable {a ω₀ t : ℝ} (b : Band a ω₀)
include b

theorem compression {L B Z : ℝ} (bp : 0 < B) (zp : 0 < Z) (u : L*B ≤ 36*π)
    (v : Z ≤ 0.24*ω₀^2*L) (i : 2048*d a^2*ω₀^6 ≤ B*Z^5) :
    d a*B ≤ 3.14*Z := by
  have w := b.pos
  have low := b.dp
  have e : B*Z ≤ 0.24*ω₀^2*(36*3.15) := by
    linarith only [mul_le_mul_of_nonneg_left v bp.le,
      mul_le_mul_of_nonneg_left (show L*B ≤ 36*3.15 by linarith [pi_lt_d2])
        (sq_nonneg ω₀)]
  have j := pow_le_pow_left₀ (mul_nonneg bp.le zp.le) e 3
  have f : 2048*ω₀^6*(d a*B)^2 ≤ 2048*ω₀^6*(3.14*Z)^2 := by
    linarith only [mul_le_mul_of_nonneg_right i (sq_nonneg B),
      mul_le_mul_of_nonneg_left j (sq_nonneg Z),pow_nonneg w.le 6,
      mul_nonneg (pow_nonneg w.le 6) (sq_nonneg Z)]
  have g := le_of_mul_le_mul_left f (by positivity)
  nlinarith [mul_pos low bp]

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

variable {a ω₀ t : ℝ} (b : Band a ω₀)
include b

theorem first_total {Z B Y : ℝ} (zp : 0 ≤ Z) (bp : 0 ≤ B) (s : 0.25*B ≤ Y)
    (v : d a*B ≤ 3.14*Z) :
    (1.03*B-0.36*Y)*mix a ω₀^2+0.041*Z ≤ 3*mass a ω₀*Z := by
  have w := mass_pos b
  have mp : 0 ≤ mass a ω₀ := by linarith
  have j : mix a ω₀^2*B ≤ (1.87/2)*3.14*mass a ω₀*Z := by
    rw [mix_sq b]
    linarith only [mul_le_mul_of_nonneg_left v mp,
      mul_le_mul_of_nonneg_right b.base.D_range.2 (mul_nonneg mp (mul_nonneg b.dp.le bp))]
  linarith only [j,mul_le_mul_of_nonneg_right s (sq_nonneg (mix a ω₀)),
    mul_le_mul_of_nonneg_right w zp,zp]

theorem second_total {Z Y : ℝ} (zp : 0 ≤ Z) (v : Y ≤ 0.4*(1.30*R a)^2*Z) :
    1.56*Y*mix a ω₀^2+0.041*Z ≤ 2*mass a ω₀*Z := by
  have w := mass_pos b
  have mp : 0 ≤ mass a ω₀ := by linarith
  linarith only [mul_le_mul_of_nonneg_right v (sq_nonneg (mix a ω₀)),
    congrArg (fun x => x*Z) (ratio_sq b),
    mul_le_mul_of_nonneg_left b.base.H_range.2 (mul_nonneg mp zp),
    mul_le_mul_of_nonneg_right w zp,zp]

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

theorem improve_once {M S a B : ℝ}
    (base : |a| ≤ 1/2) (bp : 0 < B) (m : M^2*B ≤ 164*S)
    (e : 0.06*S ≤ loss M*a^2*B) : M ≤ |a| := by
  have v : 0.06*M^2 ≤ 164*loss M*a^2 := by
    apply le_of_mul_le_mul_right _ bp
    linarith only [m,e]
  unfold loss at v
  by_contra! h
  have r := abs_nonneg a
  have l : 0 < M := r.trans_lt h
  have i : a^2 ≤ M*0.5 := by
    linarith only [sq_abs a, mul_le_mul h.le base r l.le]
  linarith only [v,mul_le_mul_of_nonneg_left i l.le,
    pow_lt_pow_left₀ h r (by decide : (2:ℕ) ≠ 0),sq_abs a,sq_nonneg a]

theorem improve_twice {M S a B : ℝ}
    (bp : 0 < B) (m : M^2*B ≤ 164*S)
    (e : 0.156*S ≤ 0.000188*a^2*B) : M ≤ 0.45* |a| := by
  have v : 0.156*M^2 ≤ 164*0.000188*a^2 := by
    apply le_of_mul_le_mul_right _ bp
    linarith only [m,e]
  nlinarith [sq_abs a,abs_nonneg a,sq_nonneg a]

end ClosedSimilarity.Paired

namespace ClosedSimilarity.Paired

theorem ratio_first {f M : ℝ} (h : 0 ≤ f) (s : |f^2-1| ≤ M) (m : M ≤ 1/2) :
    0.7 ≤ f ∧ f ≤ 1.25 := by
  constructor <;> nlinarith [abs_le.mp s]

theorem ratio_last {f M : ℝ} (h : 0 ≤ f) (s : |f^2-1| ≤ M) (m : M ≤ 0.45*(1/2)) :
    0.87 ≤ f ∧ f ≤ 1.12 := by
  constructor <;> nlinarith [abs_le.mp s]

theorem error_last {f M e a : ℝ} (h : 0 ≤ f) (s : |f^2-1| ≤ M) (m : M ≤ 0.45*(1/2))
    (u : |e| ≤ 0.011* |a|) : |1-f*(1+e)| ≤ 0.54*M+0.013* |a| := by
  obtain ⟨i,j⟩ := ratio_last h s m
  have b : |1-f| *(1+f) ≤ M := by
    rw [←abs_of_nonneg (show 0 ≤ 1+f by linarith),←abs_mul,
      show (1-f)*(1+f)= -(f^2-1) by ring,abs_neg]
    exact s
  rw [show 1-f*(1+e)=(1-f)-f*e by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg h]
  linarith only [b,mul_le_mul_of_nonneg_left i (abs_nonneg (1-f)),abs_nonneg (1-f),
    mul_le_mul j u (abs_nonneg e) (by norm_num),abs_nonneg a]

end ClosedSimilarity.Paired

#print axioms ClosedSimilarity.Paired.length_cap
#print axioms ClosedSimilarity.Paired.moment_floor
#print axioms ClosedSimilarity.Paired.force_moment
#print axioms ClosedSimilarity.Paired.compression
#print axioms ClosedSimilarity.Paired.first_total
#print axioms ClosedSimilarity.Paired.second_total
#print axioms ClosedSimilarity.Paired.improve_once
#print axioms ClosedSimilarity.Paired.improve_twice
#print axioms ClosedSimilarity.Paired.ratio_first
#print axioms ClosedSimilarity.Paired.ratio_last
#print axioms ClosedSimilarity.Paired.error_last
