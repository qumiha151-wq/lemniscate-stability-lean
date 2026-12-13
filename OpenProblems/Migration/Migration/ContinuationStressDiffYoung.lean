import Migration.ContinuationStressDiffPrimitive

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery
open PhysicalModes
set_option maxHeartbeats 1200000

private theorem jet_sub {f g : ℝ → ℝ} (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g)
    (n : ℕ) (x : ℝ) :
    iteratedDeriv n (f-g) x = iteratedDeriv n f x - iteratedDeriv n g x := by
  induction n generalizing x with
  | zero => simp only [iteratedDeriv_zero,Pi.sub_apply]
  | succ j ih =>
    rw [iteratedDeriv_succ, funext ih]
    exact ((diff_jet sf j x).sub (diff_jet sg j x)).deriv

private theorem sq_young {a : ℝ} (ha : 0 ≤ a) (u v : ℝ) :
    a*|u^2-v^2| ≤ (u-v)^2 + (a^2/2)*(u^2+v^2) := by
  rw [←abs_of_nonneg ha,←abs_mul, sq_abs]
  exact abs_le.mpr
    ⟨by nlinarith only [sq_nonneg (2*(u-v)+a*(u+v)),sq_nonneg (a*(u-v))],
     by nlinarith only [sq_nonneg (2*(u-v)-a*(u+v)),sq_nonneg (a*(u-v))]⟩

private theorem stress_young_pt {a B u v p q : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ B)
    (hu : u^2 ≤ B) (hv : v^2 ≤ B) :
    a*|(p^2-u^4/2)-(q^2-v^4/2)| ≤
      B*((u-v)^2+(p-q)^2) + (B*a^2/2)*((u^2+p^2)+(v^2+q^2)) := by
  have b : 0 ≤ B := zero_le_one.trans hb
  have hu4 : |u^4/2-v^4/2| ≤ B*|u^2-v^2| := by
    rw [show u^4/2-v^4/2 = (u^2+v^2)/2*(u^2-v^2) by ring,abs_mul,
      abs_of_nonneg (show 0 ≤ (u^2+v^2)/2 by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have h₁ := mul_le_mul_of_nonneg_left (sq_young ha u v) b
  have h₂ := mul_le_mul_of_nonneg_left (sq_young ha p q) b
  have h₃ := mul_le_mul_of_nonneg_right hb (mul_nonneg ha (abs_nonneg (p^2-q^2)))
  rw [show (p^2-u^4/2)-(q^2-v^4/2) = (p^2-q^2)-(u^4/2-v^4/2) by ring]
  refine le_trans (mul_le_mul_of_nonneg_left
    ((abs_sub ..).trans (add_le_add_right hu4 _)) ha) ?_
  linarith only [h₁,h₂,h₃]

private def pairSq (f : ℝ → ℝ) (x : ℝ) :=
  (iteratedDeriv 1 f x)^2 + (iteratedDeriv 2 f x)^2

private theorem pairSq_cont {f : ℝ → ℝ} (sf : ContDiff ℝ ∞ f) : Continuous (pairSq f) :=
  ((smooth_jet sf 1).pow 2).add ((smooth_jet sf 2).pow 2)

private theorem pairSq_total {f : ℝ → ℝ} (sf : ContDiff ℝ ∞ f) :
    (∫ y in (0:ℝ)..period, pairSq f y) = jetEn 1 f + jetEn 2 f := by
  exact intervalIntegral.integral_add (((smooth_jet sf 1).pow 2).intervalIntegrable ..)
    (((smooth_jet sf 2).pow 2).intervalIntegrable ..)

theorem stress_diff_young {B : ℝ} (hb : 1 ≤ B) {f g : ℝ → ℝ}
    (sf : ContDiff ℝ ∞ f) (pf : Function.Periodic f period)
    (sg : ContDiff ℝ ∞ g) (pg : Function.Periodic g period)
    (hf : jetEn 1 f + jetEn 2 f ≤ B) (hg : jetEn 1 g + jetEn 2 g ≤ B)
    (a : ℝ) (ha : 0 ≤ a) :
    a*(∫ x in (0:ℝ)..period, |stress f x - stress g x|) ≤
      B*(jetEn 1 (f-g)+jetEn 2 (f-g)) + B^2*a^2 := by
  have aux {u : ℝ → ℝ} (su : ContDiff ℝ ∞ u) (pu : Function.Periodic u period)
      (hu : jetEn 1 u + jetEn 2 u ≤ B) (x : ℝ) (hx : x ∈ Icc 0 period) :
      (iteratedDeriv 1 u x)^2 ≤ B := by
    have hi := first_jet_young su pu x hx 1 zero_le_one
    simp only [one_pow,one_mul] at hi
    exact hi.trans hu
  let c := B*a^2/2
  have cd : Continuous (fun x => a*|stress f x - stress g x|) :=
    continuous_const.mul ((continuous_stress (sf.of_le (by decide))).sub
      (continuous_stress (sg.of_le (by decide)))).abs
  have c₁ : Continuous (fun x => B*pairSq (f-g) x) :=
    continuous_const.mul (pairSq_cont (sf.sub sg))
  have c₂ : Continuous (fun x => c*(pairSq f x + pairSq g x)) :=
    continuous_const.mul ((pairSq_cont sf).add (pairSq_cont sg))
  have pt (x : ℝ) (hx : x ∈ Icc 0 period) :
      a*|stress f x - stress g x| ≤ B*pairSq (f-g) x + c*(pairSq f x + pairSq g x) := by
    unfold pairSq stress
    rw [jet_sub sf sg 1 x,jet_sub sf sg 2 x]
    exact stress_young_pt ha hb (aux sf pf hf x hx) (aux sg pg hg x hx)
  have q := intervalIntegral.integral_mono_on (μ:=volume) period_pos.le
    (cd.intervalIntegrable ..) ((c₁.add c₂).intervalIntegrable ..) pt
  simp only [Pi.add_apply] at q
  rw [intervalIntegral.integral_add (c₁.intervalIntegrable ..) (c₂.intervalIntegrable ..),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      ((pairSq_cont sf).intervalIntegrable ..) ((pairSq_cont sg).intervalIntegrable ..),
    pairSq_total (f:=f-g) (sf.sub sg), pairSq_total sf, pairSq_total sg] at q
  refine q.trans (add_le_add_right ?_ _)
  have b := zero_le_one.trans hb
  have hc : 0 ≤ c := by unfold c; positivity
  exact (mul_le_mul_of_nonneg_left (add_le_add hf hg) hc).trans_eq (by unfold c; ring)

end MigrationGeometry.RestartDuhamel.AngleRecovery
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.stress_diff_young
