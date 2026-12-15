import Migration.HalfEmission

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes GeometricRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {a b M : ℝ} {z g : ℝ → ℝ → ℝ}

def weighted (a : ℝ) (z : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  max (|z t x| * eighth (t-a)) (|iteratedDeriv 2 (z t) x| * eighth (t-a)^5)

@[simp] theorem weighted_zero (a : ℝ) (z : ℝ → ℝ → ℝ) (x : ℝ) : weighted a z a x = 0 := by
  simp [weighted]

theorem EnergyPath.maximizer (p : EnergyPath a b z g M) (ab : a ≤ b) :
    ∃ v ∈ Icc a b, ∃ y ∈ Icc 0 period, ∀ t ∈ Icc a b, ∀ x,
      weighted a z t x ≤ weighted a z v y := by
  let S := Icc a b ×ˢ Icc (0:ℝ) period
  have comp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have mem : (a,0) ∈ S := ⟨left_mem_Icc.mpr ab,left_mem_Icc.mpr period_pos.le⟩
  have ce : Continuous (fun p : ℝ × ℝ => eighth (p.1-a)) :=
    eighth_cont.comp (continuous_fst.sub continuous_const)
  have cont : ContinuousOn (Function.uncurry (weighted a z)) S :=
    (show Continuous (fun q : ℝ × ℝ => max q.1 q.2) from continuous_fst.max continuous_snd).comp_continuousOn
      ((p.continuous.abs.mul ce.continuousOn).prodMk (p.second.abs.mul (ce.pow 5).continuousOn))
  obtain ⟨⟨v,y⟩,hv,top⟩ := comp.exists_isMaxOn ⟨_,mem⟩ cont
  refine ⟨v,hv.1,y,hv.2,?_⟩
  intro t ht x
  have per : Function.Periodic (weighted a z t) period := by
    intro s
    rw [weighted,weighted,p.per t ht s,periodic_jet (p.per t ht) 2 s]
  obtain ⟨u,hu,e⟩ := per.exists_mem_Ico₀ period_pos x
  rw [e]
  exact top (show (t,u) ∈ S from ⟨ht,Ico_subset_Icc_self hu⟩)

theorem weighted_half {v t J : ℝ} (av : a < v) (t0 : (v-a)/2 ≤ t-a)
    (h : ∀ x, weighted a z t x ≤ J) :
    (∀ x, |z t x| * eighth (v-a) ≤ 9/8*J) ∧
    ∀ x, |iteratedDeriv 2 (z t) x| * eighth (v-a)^5 ≤ 8/5*J := by
  obtain ⟨lo,hi⟩ := eighth_ratio (sub_pos.mpr av) t0
  constructor
  · intro x
    apply (mul_le_mul_of_nonneg_left lo (abs_nonneg (z t x))).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (max_le_iff.mp (h x)).1 (by norm_num)
  · intro x
    apply (mul_le_mul_of_nonneg_left hi (abs_nonneg (iteratedDeriv 2 (z t) x))).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (max_le_iff.mp (h x)).2 (by norm_num)

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.EnergyPath.maximizer
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.weighted_half
