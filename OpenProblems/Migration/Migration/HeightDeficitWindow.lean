import Migration.AngularMeshSeparation

/-! Detecting strict migration from a space-time mean-square position budget. -/
noncomputable section
open MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
namespace MigrationGeometry.HeightDeficit

/-- The squared vertical distance to the upper half-plane with boundary at `h`. -/
def deficit (h y : ℝ) : ℝ := (max 0 (h-y))^2

theorem deficit_le_position_error {h y z : ℝ} (hz : h ≤ z) :
    deficit h y ≤ (z-y)^2 := by
  have e : max 0 (h-y) ≤ |z-y| :=
    max_le (abs_nonneg _) ((sub_le_sub_right hz _).trans (le_abs_self _))
  simpa only [deficit,sq_abs] using pow_le_pow_left₀ (le_max_left 0 (h-y)) e 2

/-- Crossing below `H` contributes the two affine cones on either side of the
contact to a full-period squared deficit. Only the true height needs a slope bound. -/
theorem contact_cost {P B H g x : ℝ} {Y : ℝ → ℝ}
    (bp : 0 < B) (gp : 0 < g) (room : 2*(g/B) ≤ P)
    (per : Function.Periodic Y P) (cy : Continuous Y)
    (lip : ∀ u v, |Y u-Y v| ≤ B*|u-v|) (contact : Y x ≤ H) :
    2*g^3/(3*B) ≤ ∫ s in (0:ℝ)..P, deficit (H+g) (Y s) := by
  let r := g/B
  let F := fun s => deficit (H+g) (Y s)
  have rn : 0 ≤ r := (div_pos gp bp).le
  have br : B*r = g := by dsimp [r]; field_simp
  have cf : Continuous F := (continuous_const.max (continuous_const.sub cy)).pow 2
  have pf : Function.Periodic F P := fun s => by simp only [F,per s]
  have lower (s : ℝ) (hs : s ∈ Icc 0 r) (y : ℝ) (dist : |y-x|=s) :
      (g-B*s)^2 ≤ F y := by
    have diff := (abs_le.mp (lip y x)).2
    rw [dist] at diff
    have pos : 0 ≤ g-B*s := by linarith only [mul_le_mul_of_nonneg_left hs.2 bp.le,br]
    exact pow_le_pow_left₀ pos ((show g-B*s ≤ H+g-Y y by linarith only [diff,contact]).trans
      (le_max_right 0 _)) 2
  have ct : Continuous (fun s : ℝ => 2*(g-B*s)^2) := by fun_prop
  have left : Continuous (fun s : ℝ => F (x-s)) := cf.comp (continuous_const.sub continuous_id)
  have right : Continuous (fun s : ℝ => F (x+s)) := cf.comp (continuous_const.add continuous_id)
  have bound := intervalIntegral.integral_mono_on (μ:=volume) rn (ct.intervalIntegrable ..)
    ((left.add right).intervalIntegrable ..) (fun s hs => show 2*(g-B*s)^2 ≤ F (x-s)+F (x+s) by
      have a := lower s hs (x-s) (by rw [show x-s-x= -s by ring,abs_neg,abs_of_nonneg hs.1])
      have b := lower s hs (x+s) (by rw [show x+s-x=s by ring,abs_of_nonneg hs.1])
      linarith only [a,b])
  let Q := fun s : ℝ => 2*(g^2*s-g*B*s^2+B^2*s^3/3)
  have dq (s : ℝ) : HasDerivAt Q (2*(g-B*s)^2) s := by
    have d := hasDerivAt_id s
    apply ((((d.const_mul (g^2)).sub ((d.pow 2).const_mul (g*B))).add
      (((d.pow 3).const_mul (B^2)).div_const 3)).const_mul 2).congr_deriv
    dsimp; ring
  have eval : Q r-Q 0=2*g^3/(3*B) := by dsimp [Q,r]; field_simp; ring
  change (∫ s in (0:ℝ)..r,2*(g-B*s)^2) ≤ (∫ s in (0:ℝ)..r,F (x-s)+F (x+s)) at bound
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>dq s) (ct.intervalIntegrable ..),
    eval,intervalIntegral.integral_add (f:=fun s=>F (x-s)) (g:=fun s=>F (x+s))
      (left.intervalIntegrable ..) (right.intervalIntegrable ..),
    intervalIntegral.integral_comp_sub_left,intervalIntegral.integral_comp_add_left,sub_zero,add_zero,
    intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable ..) (cf.intervalIntegrable ..)] at bound
  have extend := intervalIntegral.integral_mono_interval (μ:=volume) (f:=F)
    (le_refl (x-r)) (show x-r ≤ x+r by linarith) (show x+r ≤ x-r+P by linarith only [room])
    (Filter.Eventually.of_forall fun s => sq_nonneg _) (cf.intervalIntegrable ..)
  rw [pf.intervalIntegral_add_eq (x-r) 0,zero_add] at extend
  exact bound.trans extend

/-- A sufficiently small one-sided space-time position budget yields one time
and one strict line separating the entire initial and selected curves. -/
theorem migration_of_window_budget {P B H g a b : ℝ} (Y : ℝ → ℝ → ℝ)
    {ι : Type*} (early : ι → ℝ) (cost : ℝ → ℝ)
    (bp : 0 < B) (gp : 0 < g) (room : 2*(g/B) ≤ P) (ab : a < b)
    (per : ∀ t ∈ Icc a b, Function.Periodic (Y t) P)
    (cy : ∀ t ∈ Icc a b, Continuous (Y t))
    (lip : ∀ t ∈ Icc a b, ∀ u v, |Y t u-Y t v| ≤ B*|u-v|)
    (initial : ∀ i, early i ≤ H)
    (cover : ∀ t ∈ Icc a b, (∫ s in (0:ℝ)..P, deficit (H+g) (Y t s)) ≤ cost t)
    (hc : IntervalIntegrable cost volume a b)
    (budget : (∫ t in a..b, cost t) < (b-a)*(2*g^3/(3*B))) :
    ∃ t ∈ Icc a b, ∃ line : ℝ, (∀ i, early i < line) ∧ (∀ x ∈ Icc 0 P, line < Y t x) := by
  have someTime : ∃ t ∈ Icc a b, cost t < 2*g^3/(3*B) := by
    by_contra! h
    have e := intervalIntegral.integral_mono_on (μ:=volume) ab.le
      (f:=fun _=>2*g^3/(3*B)) intervalIntegrable_const hc (fun t ht=>h t ht)
    rw [intervalIntegral.integral_const,smul_eq_mul] at e
    exact (not_lt_of_ge e) budget
  obtain ⟨t,ht,small⟩ := someTime
  have pp : 0 ≤ P := by linarith [div_pos gp bp]
  obtain ⟨x,hx,minimum⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr pp) (cy t ht).continuousOn
  have above : H < Y t x := by
    by_contra! contact
    exact (not_lt_of_ge ((contact_cost bp gp room (per t ht) (cy t ht) (lip t ht) contact).trans
      (cover t ht))) small
  refine ⟨t,ht,(H+Y t x)/2,fun i=>by linarith [initial i],fun y hy=>?_⟩
  have m : Y t x ≤ Y t y := minimum hy
  linarith

end MigrationGeometry.HeightDeficit
#print axioms MigrationGeometry.HeightDeficit.migration_of_window_budget
