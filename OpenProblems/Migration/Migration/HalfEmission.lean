import Migration.HalfTime

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
open PhysicalModes GeometricRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {m : ℕ} {t A B M : ℝ} {f : ℝ → ℝ}

/-- A spatial L² input needs no bound on any derivative. -/
theorem launch_readout (ht : 0 < t) (small : t ≤ (1/25:ℝ)^4) (cf : Continuous f)
    (pf : Function.Periodic f period) (hp : 0 ≤ M)
    (en : Laurent.circleEnergy (liftAngle f) ≤ M^2)
    (ker : ∀ {h : ℝ}, 0 < h → h ≤ 1/25 → Bounds m h A B) (bp : 0 ≤ B) (x : ℝ) :
    ‖readout m t (liftAngle f) x‖ * eighth t ^ (2*m+1) ≤ B*M := by
  have pos := root_pos ht
  have h := (ker pos (root_small ht.le small)).readout_l2 pos
    (f:=liftAngle f) (Complex.continuous_ofReal.comp cf) (lift_periodic pf) x
  rw [root_pow ht.le] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,← pow_mul,Nat.mul_comm (2*m+1) 2,pow_mul,eighth_sq ht.le]
  exact h.trans (mul_le_mul_of_nonneg_left en (sq_nonneg B))

theorem ModePath.restrict {a b l r : ℝ} {u g : ℝ → ℝ → ℂ}
    (p : ModePath a b u g) (lo : a ≤ l) (hi : r ≤ b) : ModePath l r u g where
  cont := p.cont.mono (Set.prod_mono (Icc_subset_Icc lo hi) (Subset.refl _))
  source := p.source.mono (Set.prod_mono (Icc_subset_Icc lo hi) (Subset.refl _))
  modal _ hs := p.modal _ ⟨lo.trans_lt hs.1,hs.2.trans_le hi⟩

/-- All hypotheses are local to a single closed time interval. -/
structure EnergyPath (a b : ℝ) (z g : ℝ → ℝ → ℝ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  modes : ModePath a b (fun t => liftAngle (z t)) (fun t => liftAngle (g t))
  smooth : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (z t)
  per : ∀ t ∈ Icc a b, Function.Periodic (z t) period
  cg : ∀ t ∈ Ioo a b, Continuous (g t)
  pg : ∀ t ∈ Ioo a b, Function.Periodic (g t) period
  energy : ∀ t ∈ Icc a b, Laurent.circleEnergy (liftAngle (z t)) ≤ M^2
  continuous : ContinuousOn (Function.uncurry z) (Icc a b ×ˢ Icc 0 period)
  second : ContinuousOn (Function.uncurry (fun t => iteratedDeriv 2 (z t)))
    (Icc a b ×ˢ Icc 0 period)

variable {a b l v : ℝ} {z g : ℝ → ℝ → ℝ}

theorem EnergyPath.local_estimate (p : EnergyPath a b z g M) (lo : a ≤ l) (hi : v ≤ b)
    (pos : l < v) (small : v-l < (1/25:ℝ)^4) {N : ℝ} (hp : 0 ≤ N)
    (cost : ∀ t ∈ Ioo l v, ∀ x, |g t x| ≤ N)
    (hm : m < 4) (ker : ∀ {h : ℝ}, 0 < h → h ≤ 1/25 → Bounds m h A B)
    (ap : 0 ≤ A) (bp : 0 ≤ B) (x : ℝ) :
    |iteratedDeriv m (z v) x| ≤ B*M / eighth (v-l)^(2*m+1) + A*N*allowance m (v-l) := by
  have st : l ∈ Icc a b := ⟨lo,pos.le.trans hi⟩
  have ed : v ∈ Icc a b := ⟨lo.trans pos.le,hi⟩
  have sub : Ioo l v ⊆ Ioo a b := Ioo_subset_Ioo lo hi
  have h := (p.modes.restrict lo hi).window pos.le (lift_smooth (p.smooth l st))
    (lift_periodic (p.per l st)) (lift_smooth (p.smooth v ed)) (lift_periodic (p.per v ed))
    hm ker small ap hp (fun t ht => Complex.continuous_ofReal.comp (p.cg t (sub ht)))
    (fun t ht => lift_periodic (p.pg t (sub ht)))
    (fun t ht y => by simpa only [liftAngle,Complex.norm_real,Real.norm_eq_abs] using cost t ht y) x
  have old := (le_div_iff₀ (pow_pos (eighth_pos (sub_pos.mpr pos)) (2*m+1))).mpr
    (launch_readout (sub_pos.mpr pos) small.le (p.smooth l st).continuous (p.per l st)
      p.nonneg (p.energy l st) ker bp x)
  have d := (norm_sub_norm_le _ _).trans h
  rw [lift_jet (p.smooth v ed) hm.le,Complex.norm_real,Real.norm_eq_abs] at d
  linarith only [d,old]

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.launch_readout
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.ModePath.restrict
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.HeatBudget.EnergyPath.local_estimate
