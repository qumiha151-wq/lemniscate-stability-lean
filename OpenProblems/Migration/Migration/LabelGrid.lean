import Migration.LabelJoin
import Mathlib.Analysis.Convex.Deriv

noncomputable section
open Set
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
open GeometricRate ProjectedAngle PhysicalModes
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

/-- The parabolic interpolation bound only requires a lower bound on
the second derivative. -/
theorem cell_upper {h v a : ℝ → ℝ} {K l r x : ℝ} (hk : 0 ≤ K)
    (dh : ∀ y, HasDerivAt h (v y) y) (dv : ∀ y, HasDerivAt v (a y) y)
    (low : ∀ y ∈ Icc l r, -K ≤ a y) (hx : x ∈ Icc l r) :
    h x ≤ max (h l) (h r) + K*(r-l)^2/8 := by
  let m := (l+r)/2
  let H := fun y => h y + K/2*(y-m)^2
  let V := fun y => v y + K*(y-m)
  have d (y : ℝ) : HasDerivAt H (V y) y := by
    apply ((dh y).add ((((hasDerivAt_id' y).sub_const m).pow 2).const_mul (K/2))).congr_deriv
    simp only [V,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    ring
  have dd (y : ℝ) : HasDerivAt V (a y+K) y := by
    apply ((dv y).add (((hasDerivAt_id' y).sub_const m).const_mul K)).congr_deriv
    rw [mul_one]
  have cv : ConvexOn ℝ (Icc l r) H := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (f':=V) (f'':=fun y => a y+K)
      (convex_Icc l r) (fun y _ => (d y).continuousAt.continuousWithinAt)
      (fun y _ => (d y).hasDerivWithinAt) (fun y _ => (dd y).hasDerivWithinAt)
    exact fun y hy => neg_le_iff_add_nonneg.mp (low y (interior_subset hy))
  have lr := hx.1.trans hx.2
  have bound := cv.le_on_segment (left_mem_Icc.mpr lr) (right_mem_Icc.mpr lr)
    (show x ∈ segment ℝ l r by rw [segment_eq_Icc lr]; exact hx)
  refine (le_add_of_nonneg_right (show 0 ≤ K/2*(x-m)^2 by positivity)).trans (bound.trans ?_)
  apply max_le
  · unfold H m
    linarith only [le_max_left (h l) (h r)]
  · unfold H m
    linarith only [le_max_right (h l) (h r)]

private theorem grid_upper {h v a : ℝ → ℝ}
    (dh : ∀ y, HasDerivAt h (v y) y) (dv : ∀ y, HasDerivAt v (a y) y)
    (low : ∀ y ∈ Icc 0 period, -(133/2) ≤ a y)
    (ph : Function.Periodic h period)
    (nodes : ∀ i : Fin 2048, h (period * (i.val:ℝ)/2048) ≤ -(71/10000))
    (x : ℝ) : h x ≤ -(7/1000) := by
  obtain ⟨y,hy,eq⟩ := ph.exists_mem_Ico₀ period_pos x
  rw [eq]
  let d := period/2048
  have dp : 0 < d := div_pos period_pos (by norm_num)
  have size : (2048:ℝ)*d = period := by unfold d; ring
  have node (i : ℕ) (hi : i ≤ 2048) : h (i*d) ≤ -(71/10000) := by
    rcases hi.eq_or_lt with e|l
    · subst i
      rw [show ((2048:ℕ):ℝ)=2048 by norm_num,size]
      simpa only [Nat.cast_zero,mul_zero,zero_div,zero_add,ph 0] using
        (show h (period * ((0:ℕ):ℝ)/2048 + period) ≤ -(71/10000) by
          rw [ph]; exact nodes ⟨0,by decide⟩)
    · rw [show i*d = period*i/2048 by unfold d; ring]
      exact nodes ⟨i,l⟩
  let i := ⌊y/d⌋₊
  have yp := div_nonneg hy.1 dp.le
  have il : i < 2048 := by
    apply (Nat.floor_lt yp).mpr
    rw [div_lt_iff₀ dp]
    norm_num only [Nat.cast_ofNat]
    rw [size]
    exact hy.2
  have cell : y ∈ Icc (i*d) (((i+1:ℕ):ℝ)*d) := by
    refine ⟨(le_div_iff₀ dp).mp (Nat.floor_le yp),?_⟩
    rw [Nat.cast_add,Nat.cast_one]
    exact ((div_lt_iff₀ dp).mp (Nat.lt_floor_add_one (y/d))).le
  have sub : Icc (i*d) (((i+1:ℕ):ℝ)*d) ⊆ Icc 0 period := by
    refine Icc_subset_Icc (by positivity) ?_
    exact (mul_le_mul_of_nonneg_right
      (show ((i+1:ℕ):ℝ) ≤ 2048 by exact_mod_cast il) dp.le).trans_eq size
  have est := cell_upper (by norm_num : (0:ℝ) ≤ 133/2) dh dv
    (fun _ hu => low _ (sub hu)) cell
  have width : ((i+1:ℕ):ℝ)*d - i*d = d := by push_cast; ring
  rw [width] at est
  have small : d ≤ 63/10/2048 := by unfold d period; linarith only [Real.pi_lt_d4]
  have r := pow_le_pow_left₀ dp.le small 2
  linarith only [est,r,max_le (node i il.le) (node (i+1) il)]

theorem Panel.top_grid (P : Panel) (sc : P.ρ 0 ≤ 19/2)
    (sl : ∀ x ∈ Icc 0 period, |deriv (P.f 0) x| ≤ 7)
    (nodes : ∀ i : Fin 2048, (P.Y 0 (period * (i.val:ℝ)/2048)).im ≤ -(71/10000)) :
    ∀ x, (P.Y 0 x).im ≤ -(7/1000) := by
  let h := fun x => (P.Y 0 x).im
  let V := fun x => (P.ρ 0:ℂ)*(direction (P.f 0 x)-centreDir P.f 0)
  let A := fun x => (P.ρ 0:ℂ)*(Complex.ofReal (deriv (P.f 0) x)*Complex.I*direction (P.f 0 x))
  obtain ⟨_,_,_,py,vel⟩ := raw_properties P.sf P.sr P.sb P.pf
  have sf : ContDiff ℝ ∞ (P.f 0) := P.sf.comp (contDiff_const.prodMk contDiff_id)
  have dh (x : ℝ) : HasDerivAt h (V x).im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (vel 0 x)
  have dv (x : ℝ) : HasDerivAt (fun y => (V y).im) (A x).im x := by
    have df := (sf.differentiable (by simp) x).hasDerivAt
    have d : HasDerivAt (fun y => direction (P.f 0 y))
        (Complex.ofReal (deriv (P.f 0) x)*Complex.I*direction (P.f 0 x)) x :=
      ((df.ofReal_comp.mul_const Complex.I).cexp).congr_deriv (by unfold direction; ring)
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x
      ((d.sub_const (centreDir P.f 0)).const_mul (P.ρ 0:ℂ))
  apply grid_upper dh dv _ (fun u => congrArg Complex.im (py 0 u)) nodes
  intro y hy
  have low := (abs_le.mp (Complex.abs_im_le_norm (A y))).1
  refine le_trans (neg_le_neg ?_) low
  simp only [A,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (P.hr 0 P.start),
    Complex.norm_I,unit_direction,mul_one]
  exact (mul_le_mul sc (sl y hy) (abs_nonneg _) (by norm_num)).trans (by norm_num)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.cell_upper
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.top_grid
