import Migration.ClockworkFirst
import Migration.ClockworkRegular

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace MigrationGeometry.RestartDuhamel
open Filter
open scoped Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


open PhysicalModes
namespace AngleRecovery

namespace Parametric

open Flow GeometricRate ProjectedAngle


namespace Panel

open Evolution HeightWeight

variable {P : ℕ → Panel} {k : ℕ → ℝ} {i j : ℕ} {a s : ℝ}

theorem Plan.age (p : Plan P k) (hi : i ≤ j) (hj : j ≤ 453)
    (hs : s ∈ Ioo 0 (P i).S) (ha : a ∈ Ioo 0 (P j).S) (w : i = j → s < a) :
    (P i).t s < (P j).t a := by
  rcases hi.eq_or_lt with e|l
  · subst i
    exact (P j).monotone (p.clocks j hj) (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ha) (w rfl)
  cases j with
  | zero => omega
  | succ n =>
    have m := p.ordered (show i ≤ n by omega) (by omega) (Ioo_subset_Icc_self hs)
    rw [(p.joins n (by omega)).time] at m
    exact m.trans_lt ((P _).monotone (p.clocks _ hj) (P _).start (Ioo_subset_Icc_self ha) ha.1)

def Within (P : ℕ → Panel) (j : ℕ) (a : ℝ) : Prop :=
  ∀ i ≤ j, ∀ s ∈ Ioo 0 (P i).S, (i = j → s < a) →
    let L := moment 0 ((P j).orbit a ((P j).t a - (P i).t s))
    let L₀ := period * (P i).ρ s
    L₀ * (9998/10000) ≤ L ∧ L ≤ L₀ * (10001/10000)

theorem Plan.within (p : Plan P k) (hj : j ≤ 453) (ha : a ∈ Ioo 0 (P j).S)
    (g : Safe P j a) : Within P j a := by
  intro i hi s hs w
  dsimp only
  have u := Ioo_subset_Icc_self hs
  have gap := g i hi s u (fun e => (w e).le)
  rw [(P j).measureAt_eq a (p.age hi hj hs ha w).le, (P i).measureAt_eq s le_rfl, sub_self] at gap
  have lo := (P i).lower_launch u (p.closed i (hi.trans hj) s u)
  have up := (P i).upper_launch u
  have per : 6 < period := by unfold period; linarith [Real.pi_gt_three]
  have prod : 45 ≤ period * (P i).ρ s :=
    calc
      (45:ℝ) = 6 * (15/2) := by norm_num
      _ ≤ _ := mul_le_mul per.le (p.base i (hi.trans hj) s u) (by norm_num) period_pos.le
  constructor
  · linarith only [prod,lo,(abs_lt.mp gap).1]
  · linarith only [prod,up,(abs_lt.mp gap).2]

end Panel


end Parametric

end AngleRecovery

end MigrationGeometry.RestartDuhamel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.age
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.within
