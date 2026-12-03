import Migration.ClockJacobiGrowth
import Migration.JacobiTransportArithmetic

noncomputable section
open Set MeasureTheory
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
namespace MigrationGeometry.Flow.SmoothPeriodicImmersion
variable {J : Set ℝ}

def physicalLaunchRadius (B : ℝ→SmoothPeriodicImmersion J) (r t : ℝ) : ℝ :=
  (∫u in (0:ℝ)..(B r).period,speed ((B r).position t) u)/(2*Real.pi)

/-- The source and transport ledger use dl/(2 pi) as their spatial measure. -/
def normalizedLaunchNorm (B : ℝ→SmoothPeriodicImmersion J) (r t : ℝ) : ℝ :=
  physicalLaunchNorm B r t/Real.sqrt (2*Real.pi)

def integratedLaunchNorm (B : ℝ→SmoothPeriodicImmersion J) (θ : ℝ→ℝ) (first last : ℝ) : ℝ :=
  ∫r in first..last,normalizedLaunchNorm B r (θ last)

/-- Actual geometric data for one rational row. The radius, the physical
observations, the restricted curvature form and both source and transported
norms come from this one family of immersed curves. -/
structure ClockSlabGeometry (B : ℝ→SmoothPeriodicImmersion J) (θ : ℝ→ℝ)
    (first a b : ℝ) (row : JacobiTransport.Row) (multiplier : ℝ := 1) where
  first_le : first≤a
  ordered : a≤b
  multiplierNonneg : 0≤multiplier
  width : b-a=(row.hNum:ℝ)/row.hDen
  clockDiff : ∀x∈Ioo a b,DifferentiableAt ℝ θ x
  clockNonneg : ∀x∈Ioo a b,0≤deriv θ x
  continuous : ∀r∈Icc first b,ContinuousOn (fun x=>physicalLaunchEnergy B r (θ x)) (Icc (max a r) b)
  observations : ∀r,r∈Icc first b→∀x,x∈Ioo (max a r) b→MaterialObservation B r (θ x)
  clockRate : ∀r,r∈Icc first b→∀x,x∈Ioo (max a r) b→
    deriv θ x≤(1005/1000:ℝ)*(physicalLaunchRadius B r (θ x))^4
  physicalSpectral : ∀r,r∈Icc first b→∀x,x∈Ioo (max a r) b→
    materialJacobiForm B r (θ x)≤2*((multiplier*((row.rootNum:ℝ)/row.rootDen)^4)/
      (physicalLaunchRadius B r (θ x))^4)*physicalLaunchEnergy B r (θ x)
  initialInt : IntervalIntegrable (fun r=>normalizedLaunchNorm B r (θ a)) volume first a
  terminalInt : IntervalIntegrable (fun r=>normalizedLaunchNorm B r (θ b)) volume first b
  sourceInt : IntervalIntegrable (fun r=>normalizedLaunchNorm B r (θ r)) volume a b
  source : (∫r in a..b,normalizedLaunchNorm B r (θ r))≤row.load

theorem ClockSlabGeometry.step_with_multiplier {B : ℝ→SmoothPeriodicImmersion J} {θ : ℝ→ℝ}
    {first a b M : ℝ} {row : JacobiTransport.Row} (S : ClockSlabGeometry B θ first a b row M) :
    integratedLaunchNorm B θ first b≤(integratedLaunchNorm B θ first a+row.load)*Real.exp (row.dose*M) := by
  let root:=(row.rootNum:ℝ)/row.rootDen
  let K:=(1005/1000:ℝ)*(M*root^4)
  let G:=Real.exp (row.dose*M)
  have mp:=S.multiplierNonneg
  have kp : 0≤K:=by dsimp [K]; positivity
  have gp : 0≤G:=(Real.exp_pos _).le
  have de : row.dose*M=K*(b-a):=by
    rw [JacobiTransport.row_dose_eq,S.width]
    change _=((1005/1000:ℝ)*(M*((row.rootNum:ℝ)/row.rootDen)^4))*_
    ring
  have gain (r : ℝ) (hr : r∈Icc first b) :
      normalizedLaunchNorm B r (θ b)≤normalizedLaunchNorm B r (θ (max a r))*G := by
    have hb:=max_le S.ordered hr.2
    have inside (x : ℝ) (hx : x∈Ioo (max a r) b) : x∈Ioo a b := ⟨(le_max_left _ _).trans_lt hx.1,hx.2⟩
    have rate (x : ℝ) (hx : x∈Ioo (max a r) b) :
        deriv θ x*materialJacobiForm B r (θ x)≤2*K*physicalLaunchEnergy B r (θ x) := by
      let o:=S.observations r hr x hx
      have ht : θ x∈J:=o.timeSubset o.timeMem
      have rad : 0<physicalLaunchRadius B r (θ x) :=
        div_pos ((B r).materialSlice ht).length_pos (by positivity)
      exact clocked_rate_of_radius (physicalLaunchEnergy_nonnegative B r (θ x))
        (S.clockNonneg x (inside x hx)) rad (mul_nonneg mp (by positivity))
        (S.clockRate r hr x hx) (S.physicalSpectral r hr x hx)
    have point:=clockedLaunchNorm_growth B θ hb (S.continuous r hr) (fun x h=>S.clockDiff x (inside x h))
      (S.observations r hr) rate
    have eg : Real.exp (K*(b-max a r))≤G := by
      change _≤Real.exp (row.dose*M)
      rw [de]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left (le_max_left _ _) _) kp)
    have h:=point.trans (mul_le_mul_of_nonneg_left eg (Real.sqrt_nonneg _))
    unfold normalizedLaunchNorm
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)
  have whole:=S.first_le.trans S.ordered
  have inc1 : uIcc first a⊆uIcc first b := by
    rw [uIcc_of_le S.first_le,uIcc_of_le whole]
    exact Icc_subset_Icc le_rfl S.ordered
  have inc2 : uIcc a b⊆uIcc first b := by
    rw [uIcc_of_le S.ordered,uIcc_of_le whole]
    exact Icc_subset_Icc S.first_le le_rfl
  have t₁:=S.terminalInt.mono_set inc1
  have t₂:=S.terminalInt.mono_set inc2
  have left:=intervalIntegral.integral_mono_on (μ:=volume) S.first_le t₁ (S.initialInt.mul_const G)
    (fun r hr=>by simpa only [max_eq_left hr.2] using gain r ⟨hr.1,hr.2.trans S.ordered⟩)
  have right:=intervalIntegral.integral_mono_on (μ:=volume) S.ordered t₂ (S.sourceInt.mul_const G)
    (fun r hr=>by simpa only [max_eq_right hr.1] using gain r ⟨S.first_le.trans hr.1,hr.2⟩)
  rw [intervalIntegral.integral_mul_const] at left right
  unfold integratedLaunchNorm
  rw [←intervalIntegral.integral_add_adjacent_intervals t₁ t₂,add_mul]
  exact add_le_add left (right.trans (mul_le_mul_of_nonneg_right S.source gp))

theorem ClockSlabGeometry.step {B : ℝ→SmoothPeriodicImmersion J} {θ : ℝ→ℝ}
    {first a b : ℝ} {row : JacobiTransport.Row} (S : ClockSlabGeometry B θ first a b row) :
    integratedLaunchNorm B θ first b≤(integratedLaunchNorm B θ first a+row.load)*Real.exp row.dose := by
  simpa only [mul_one] using S.step_with_multiplier

end MigrationGeometry.Flow.SmoothPeriodicImmersion
#print axioms MigrationGeometry.Flow.SmoothPeriodicImmersion.ClockSlabGeometry.step
