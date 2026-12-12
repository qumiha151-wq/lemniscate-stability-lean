import Migration.TurnCenterProjection
noncomputable section
namespace MigrationGeometry.Flow.TurnCenter
open Real

/-- The normalized standard deviation t and a = n t² suffice,
without a Fourier coefficient of the evolving curve. -/
def WidthCap (t a : ℝ) : Prop :=
  t≤23/100 ∧ a≤5/4 ∧ (33/20+π/2*a)*t+t^2≤12/25

theorem width_cap_mono {s t a b : ℝ} (h : WidthCap t b)
    (s0 : 0≤s) (a0 : 0≤a) (st : s≤t) (ab : a≤b) : WidthCap s a :=
  ⟨st.trans h.1,ab.trans h.2.1,
    (add_le_add (mul_le_mul (add_le_add_right
        (mul_le_mul_of_nonneg_left ab (by positivity)) _) st s0 (by have:=a0.trans ab; positivity))
      (pow_le_pow_left₀ s0 st 2)).trans h.2.2⟩

theorem width_cap_tiny {n t : ℝ} (n2 : 2≤n) (t0 : 0≤t)
    (cap : 4*π^2*(n*t^2)≤4) : WidthCap t (n*t^2) := by
  have pn : 0≤n := by linarith
  have lb : (157/50:ℝ) ≤ π := by linarith only [Real.pi_gt_d2]
  have ub : π ≤ 63/20 := by linarith only [Real.pi_lt_d2]
  have low:=pow_le_pow_left₀ (show (0:ℝ)≤157/50 by norm_num) lb 2
  have a0 : 0≤n*t^2 := by positivity
  have a : n*t^2≤13/125 := by
    linarith only [cap,mul_le_mul_of_nonneg_right low a0]
  have tc : t≤23/100 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [a,mul_le_mul_of_nonneg_right n2 (sq_nonneg t)]
  apply width_cap_mono _ t0 a0 tc a
  exact ⟨le_rfl,by norm_num,by linarith only [ub]⟩

theorem width_cap_high {n t : ℝ} (n81 : 81≤n) (t0 : 0≤t)
    (cap : 4*π^2*(n^2*t^2) ≤ 8*π+12*Real.sqrt (1+16*n^2)) :
    WidthCap t (n*t^2) := by
  have np : 0<n := by linarith
  have lb : (157/50:ℝ) ≤ π := by linarith only [Real.pi_gt_d2]
  have ub : π ≤ 63/20 := by linarith only [Real.pi_lt_d2]
  have low:=pow_le_pow_left₀ (show (0:ℝ)≤157/50 by norm_num) lb 2
  have r : Real.sqrt (1+16*n^2)≤401/100*n := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by linarith only [pow_le_pow_left₀ (by norm_num) n81 2]⟩
  have a : n*t^2≤5/4 := by
    apply le_of_mul_le_mul_left _ np
    linarith only [cap,r,n81,ub,mul_le_mul_of_nonneg_right low
      (show 0≤n^2*t^2 by positivity)]
  have tc : t≤1/8 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [a,mul_le_mul_of_nonneg_right n81 (sq_nonneg t)]
  apply width_cap_mono _ t0 (by positivity) tc a
  exact ⟨by norm_num,le_rfl,by linarith only [ub]⟩

/-- The negative curvature contribution to a projected gap is quadratic. -/
theorem signed_gap {r w u n v : ℝ} (np : 0<n)
    (r0 : 0≤r) (rw : r≤w) (v0 : -1≤v) (v1 : v≤1) :
    -(w*u^2)/(2*n) ≤ r*(n+u)*(1-v) := by
  have b : 0≤r*(1-v):=mul_nonneg r0 (sub_nonneg.mpr v1)
  have c : r*(1-v)≤2*w := by
    linarith only [rw,mul_le_mul_of_nonneg_left v0 r0]
  apply (div_le_iff₀ (by positivity : 0<2*n)).mpr
  linarith only [mul_nonneg b (sq_nonneg (2*n+u)),
    mul_le_mul_of_nonneg_right c (sq_nonneg u)]

/-- A one-dimensional consequence of the periodic fourth moment estimate. -/
theorem fourth_width {a t z Q : ℝ} (a0 : 0≤a) (ac : a≤5/4)
    (gn : 3*z^2*t^2≤4*π^2*Q) :
    -(3/2)*t^2 ≤ Q-a*z*t^2/2 := by
  have ub : π ≤ 63/20 := by linarith only [Real.pi_lt_d2]
  have k : π^2*a^2≤18 := by
    have h:=mul_le_mul (pow_le_pow_left₀ Real.pi_pos.le ub 2)
      (pow_le_pow_left₀ a0 ac 2) (sq_nonneg a) (by norm_num)
    linarith only [h]
  apply le_of_mul_le_mul_left (a:=12*π^2) _ (by positivity)
  have b:=mul_le_mul_of_nonneg_right k (show 0≤π^2*t^2 by positivity)
  linarith only [sq_nonneg ((3*z-π^2*a)*t),b,gn]

end MigrationGeometry.Flow.TurnCenter
#print axioms MigrationGeometry.Flow.TurnCenter.width_cap_high
#print axioms MigrationGeometry.Flow.TurnCenter.signed_gap
