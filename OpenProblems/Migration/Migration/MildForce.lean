import Migration.KernelFinal

/-! Single-scale interpolation and a pointwise bound for the nonlinear phase forcing. -/

noncomputable section
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
open PhysicalModes
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {r : ℝ} {f q : ℝ → ℝ}

/-- A centered difference in the scaled coordinate, with an arbitrary step. -/
theorem root_interpolate (sf : ContDiff ℝ ∞ f) (sq : ContDiff ℝ ∞ q)
    (hr : 0 < r) {h D B : ℝ} (hh : 0 < h)
    (hd : ∀ x, |rootJet r f 1 x - rootJet r q 1 x| ≤ D)
    (hb : ∀ x, |rootJet r f 3 x - rootJet r q 3 x| ≤ B) (x : ℝ) :
    |rootJet r f 2 x - rootJet r q 2 x| ≤ D/h + B*h/2 := by
  let a := fun y => x + y/r
  have da (y : ℝ) : HasDerivAt a (1/r) y := ((hasDerivAt_id' y).div_const r).const_add x
  have d {u : ℝ → ℝ} (su : ContDiff ℝ ∞ u) (n : ℕ) (y : ℝ) :
      HasDerivAt (fun z => rootJet r u n (a z)) (rootJet r u (n+1) (a y)) y := by
    apply (((diff_jet su n (a y)).div_const (r^n)).comp y (da y)).congr_deriv
    rw [rootJet,pow_succ]
    field_simp
  have upper := centered_upper hh (fun y => (d sf 1 y).sub (d sq 1 y))
    (fun y => (d sf 2 y).sub (d sq 2 y)) (fun y => hd (a y)) (fun y => hb (a y))
  have lower := centered_upper hh (fun y => (d sq 1 y).sub (d sf 1 y))
    (fun y => (d sq 2 y).sub (d sf 2 y))
    (fun y => by rw [Pi.sub_apply,abs_sub_comm]; exact hd (a y))
    (fun y => by rw [abs_sub_comm]; exact hb (a y))
  simp only [a,zero_div,add_zero] at upper lower
  exact abs_le.mpr ⟨by linarith only [lower],upper⟩

variable (sf : ContDiff ℝ ∞ f) (pf : Function.Periodic f period)
  (sq : ContDiff ℝ ∞ q) (pq : Function.Periodic q period) (hr : 0 < r) (ru : r ≤ 300)
  (hu : ∀ x, |rootJet r q 1 x| ≤ 19/10) (ht : ∀ x, |rootJet r q 2 x| ≤ 19/10)
  (hk : ∀ x, |rootJet r q 3 x| ≤ 3) (hb : ∀ x, |scalarU q x/r^3| ≤ 20)
  (hd : ∀ x, |rootJet r f 1 x - rootJet r q 1 x| ≤ 1/40000)
  (hj : ∀ x, |rootJet r f 3 x| ≤ 12)

include sf pf sq pq hr ru hu ht hk hb hd hj

theorem force_cap_sharp (x : ℝ) : |phaseNonlin f x| ≤ 54*r^4 := by
  have he (y : ℝ) : |rootJet r f 2 y - rootJet r q 2 y| ≤ 3/100 := by
    have diff (u : ℝ) : |rootJet r f 3 u - rootJet r q 3 u| ≤ 15 :=
      (abs_sub ..).trans ((add_le_add (hj u) (hk u)).trans_eq (by norm_num))
    exact (root_interpolate sf sq hr (by norm_num : (0:ℝ) < 1/500) hd diff y).trans (by norm_num)
  have hv (y : ℝ) : |rootJet r f 1 y| ≤ 2 := by
    have a := abs_le.mp (hd y)
    have b := abs_le.mp (hu y)
    exact abs_le.mpr ⟨by linarith only [a.1,b.1],by linarith only [a.2,b.2]⟩
  have hw (y : ℝ) : |rootJet r f 2 y| ≤ 2 := by
    have a := abs_le.mp (he y)
    have b := abs_le.mp (ht y)
    exact abs_le.mpr ⟨by linarith only [a.1,b.1],by linarith only [a.2,b.2]⟩
  have hu' : |scalarU f x/r^3| ≤ 21 := by
    have a := abs_le.mp (transport_gap sf pf sq pq hr (by norm_num : (19:ℝ)/10 ≤ 2)
      hv hu hw ht hj hk hd he x)
    have b := abs_le.mp (hb x)
    exact abs_le.mpr ⟨by linarith only [a.1,b.1,ru],by linarith only [a.2,b.2,ru]⟩
  have bound := nonlinear_bound hr (hv x) (hw x) hu'
  rw [abs_div,abs_of_pos (pow_pos hr 4)] at bound
  exact (div_le_iff₀ (pow_pos hr 4)).mp (bound.trans_eq (by norm_num))

theorem force_cap (x : ℝ) : |phaseNonlin f x| ≤ 64*r^4 :=
  (force_cap_sharp sf pf sq pq hr ru hu ht hk hb hd hj x).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hr.le 4))

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.root_interpolate
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.force_cap_sharp
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Square.force_cap
