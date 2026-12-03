import Migration.PhysicalJacobiTransfer

noncomputable section
open Set MeasureTheory
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
namespace MigrationGeometry.Flow.SmoothPeriodicImmersion
variable {J : Set ℝ}

def physicalLaunchNorm (B : ℝ→SmoothPeriodicImmersion J) (r t : ℝ) :=
  Real.sqrt (2*physicalLaunchEnergy B r t)

/-- Integrate the physical propagation estimate over the launch labels of one
slab. Older launches start the slab at a, newer ones start at their own clock
time. The integral of the newly launched norms is charged once. -/
theorem physicalJacobiSlab_recurrence (B : ℝ→SmoothPeriodicImmersion J) (θ : ℝ→ℝ)
    {r₀ r₁ r₂ a b K load : ℝ} (h01 : r₀≤r₁) (h12 : r₁≤r₂) (ab : a≤b) (Kpos : 0≤K)
    (old : ∀r∈Icc r₀ r₁,θ r≤a) (fresh : ∀r∈Icc r₁ r₂,θ r∈Icc a b)
    (cont : ∀r∈Icc r₀ r₂,ContinuousOn (physicalLaunchEnergy B r) (Icc (max a (θ r)) b))
    (o : ∀r, r∈Icc r₀ r₂→∀t, t∈Ioo (max a (θ r)) b→InteriorObservation B r t)
    (spectral : ∀r,∀hr : r∈Icc r₀ r₂,∀t,∀ht : t∈Ioo (max a (θ r)) b,
      (o r hr t ht).chart.form≤2*K*physicalLaunchEnergy B r t)
    (firstInt : IntervalIntegrable (fun r=>physicalLaunchNorm B r a) volume r₀ r₁)
    (lastInt : IntervalIntegrable (fun r=>physicalLaunchNorm B r b) volume r₀ r₂)
    (sourceInt : IntervalIntegrable (fun r=>physicalLaunchNorm B r (θ r)) volume r₁ r₂)
    (source : (∫r in r₁..r₂,physicalLaunchNorm B r (θ r))≤load) :
    (∫r in r₀..r₂,physicalLaunchNorm B r b) ≤
      ((∫r in r₀..r₁,physicalLaunchNorm B r a)+load)*Real.exp (K*(b-a)) := by
  let G:=Real.exp (K*(b-a))
  have gp : 0≤G:=(Real.exp_pos _).le
  have h02:=h01.trans h12
  have inc1 : uIcc r₀ r₁⊆uIcc r₀ r₂ := by
    rw [uIcc_of_le h01,uIcc_of_le h02]
    exact Icc_subset_Icc le_rfl h12
  have inc2 : uIcc r₁ r₂⊆uIcc r₀ r₂ := by
    rw [uIcc_of_le h12,uIcc_of_le h02]
    exact Icc_subset_Icc h01 le_rfl
  have last₁:=lastInt.mono_set inc1
  have last₂:=lastInt.mono_set inc2
  have bound (r : ℝ) (hr : r∈Icc r₀ r₂) (hb : max a (θ r)≤b) :
      physicalLaunchNorm B r b≤physicalLaunchNorm B r (max a (θ r))*G := by
    have p:=physicalLaunchNorm_growth B hb (cont r hr) (o r hr) (spectral r hr)
    have gain : Real.exp (K*(b-max a (θ r)))≤G :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left (le_max_left _ _) _) Kpos)
    exact p.trans (mul_le_mul_of_nonneg_left gain (Real.sqrt_nonneg _))
  have left:=intervalIntegral.integral_mono_on (μ:=volume) h01 last₁ (firstInt.mul_const G)
    (fun r hr=>by
      have h:=old r hr
      simpa only [max_eq_left h] using bound r ⟨hr.1,hr.2.trans h12⟩ (max_le ab (h.trans ab)))
  have right:=intervalIntegral.integral_mono_on (μ:=volume) h12 last₂ (sourceInt.mul_const G)
    (fun r hr=>by
      have h:=fresh r hr
      simpa only [max_eq_right h.1] using bound r ⟨h01.trans hr.1,hr.2⟩ (max_le ab h.2))
  rw [intervalIntegral.integral_mul_const] at left right
  rw [←intervalIntegral.integral_add_adjacent_intervals last₁ last₂,add_mul]
  exact add_le_add left (right.trans (mul_le_mul_of_nonneg_right source gp))

end MigrationGeometry.Flow.SmoothPeriodicImmersion
#print axioms MigrationGeometry.Flow.SmoothPeriodicImmersion.physicalJacobiSlab_recurrence
