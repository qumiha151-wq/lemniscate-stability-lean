import Migration.SlopeAccount

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
open PhysicalModes GeometricRate Flow ProjectedAngle Evolution HeightWeight HeatBudget
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

/-- A short-time bound on explicitly given launch errors. -/
def SmallSource (P : ℕ → Panel) (k : ℕ → ℝ) : Prop :=
  ∀ i ≤ 453, ∀ s ∈ Icc 0 (P i).S, ∀ j, i ≤ j → j ≤ 453 → ∀ a ∈ Ioo 0 (P j).S,
    (P i).t s < (P j).t a → (P j).t a - (P i).t s ≤ 16^4*span (k i) →
    amplitude P k i j a ≤ (k i)^4/10^12

variable {P : ℕ → Panel} {k : ℕ → ℝ} {u : ℕ → ℝ → ℝ → ℝ}
  {i j : ℕ} {a s l b : ℝ}

theorem Plan.single_change (p : Plan P k) (d : Wide P k u) (data : UniformData P k u)
    (near : SmallSource P k) (hi : i ≤ j) (hj : j ≤ 453) (hs : s ∈ Icc 0 (P i).S)
    (hl : 0 ≤ l) (hb : b ≤ (P j).S) (lb : l ≤ b) (w : i = j → s ≤ l)
    (good : ∀ v ∈ Ioo l b, AllSlices P (Guarded P (Interior P k u)) j v) :
    let D := P j
    let T := (P i).t s
    let r := k i
    Shifted (D.traceAt r T b) (D.traceAt r T l)
      (16*r^2*fare P k i j + (credit r (D.t b-T)-credit r (D.t l-T))/10^6) := by
  let D := P j
  let r := k i
  let T := (P i).t s
  have lo : l ∈ Icc 0 D.S := ⟨hl,lb.trans hb⟩
  have ins : Ioo l b ⊆ Ioo 0 D.S := Ioo_subset_Ioo hl hb
  have start := p.age_le hi hj hs lo w
  have age (v : ℝ) (hv : v ∈ Ioo l b) : T < D.t v :=
    start.trans_lt (D.monotone (p.clocks j hj) lo (Ioo_subset_Icc_self (ins hv)) hv.1)
  obtain ⟨B,cb,db,src,tot⟩ := p.partial_account hj hl hb lb start i
  obtain ⟨hr,hu⟩ := d.roots i (hi.trans hj)
  have rp : 0 < r := lt_of_lt_of_le (by norm_num) hr
  apply Shifted.mono _ tot
  apply window_change lb rp age cb db
  intro v hv
  have av := age v hv
  have va := ins hv
  obtain ⟨R,bounds⟩ := p.jacobi_bounds d data hi hj hs va (good v hv) av
  have flo : 3000 ≤ D.ρ v ^ 4 :=
    (by norm_num : (3000:ℝ) ≤ (15/2)^4).trans
      (pow_le_pow_left₀ (by norm_num) (p.base j hj v (Ioo_subset_Icc_self va)) _)
  exact ⟨R,_,_,mul_nonneg (by norm_num) amplitude_nonneg,bounds,
    (orbit_cost hr hu bounds.curve.size (sub_pos.mpr av) flo amplitude_nonneg
      (near i (hi.trans hj) s hs j hi hj v va av)).trans (src v hv)⟩

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.Panel.Plan.single_change
