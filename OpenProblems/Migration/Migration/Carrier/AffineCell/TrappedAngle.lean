import Migration.Carrier.FreeStraightening
import Migration.ContinuationExtend

/-! # Conserved displacement, trapping and physical energy decay on finite angle paths -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace AffineCell

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.GeometricRate
  RestartDuhamel.AngleRecovery
variable {r h t P D a b x y s : ℝ} {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ} {j : ℕ}

/-- Length and displacement are independent variables for an open cell. -/
def uniformSlice (u : 0 < r) (c : ContDiff ℝ ∞ f) (p : Function.Periodic f period) : Slice where
  σ := fun _ => r
  θ := f
  k := fun x => iteratedDeriv 1 f x / r
  p := fun x => iteratedDeriv 2 f x / r^2
  force := fun x => -normalRate f x / r^3
  reg := fun _ => u
  cs := continuous_const
  cf := ((smooth_jet c 3).add (((smooth_jet c 1).pow 3).div_const 2)).neg.neg.div_const _
  ps := fun _ => rfl
  pt := p
  dt := fun x => by
    simpa only [iteratedDeriv_zero,mul_div_cancel₀ _ u.ne'] using diff_jet c 0 x
  dk := fun x => by
    apply ((diff_jet c 1 x).div_const r).congr_deriv
    field_simp
  dp := fun x => by
    apply ((diff_jet c 2 x).div_const (r^2)).congr_deriv
    simp only [normalRate,neg_neg]
    field_simp
    ring

variable (u : 0 < r) (c : ContDiff ℝ ∞ f) (p : Function.Periodic f period)
include u c p

theorem perimeter : (uniformSlice u c p).len = period*r := by
  change (∫ _ in (0:ℝ)..period, r*1) = _
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one]

theorem bending : (uniformSlice u c p).energy = jetEn 1 f / r / 2 := by
  change (∫ x in (0:ℝ)..period, r*(iteratedDeriv 1 f x / r)^2)/2 = _
  congr 1
  rw [jetEn,← intervalIntegral.integral_div]
  exact intervalIntegral.integral_congr fun _ _ => by field_simp

theorem dissipation : (uniformSlice u c p).loss =
    (∫ x in (0:ℝ)..period, (normalRate f x)^2)/r^5 := by
  change (∫ x in (0:ℝ)..period, r*(-normalRate f x / r^3)^2) = _
  rw [← intervalIntegral.integral_div]
  exact intervalIntegral.integral_congr fun _ _ => by rw [div_pow,neg_sq]; field_simp

def chord (r : ℝ) (f : ℝ → ℝ) :=
  ∫ x in (0:ℝ)..period, (r:ℂ)*direction (f x)

theorem displacement : (uniformSlice u c p).advance = (chord r f).re ∧
    (uniformSlice u c p).offset = (chord r f).im := by
  have v : Continuous (fun x => (r:ℂ)*direction (f x)) :=
    continuous_const.mul (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp c.continuous).mul continuous_const))
  have l := v.intervalIntegrable (μ:=volume) 0 period
  constructor
  · change (∫ x in (0:ℝ)..period, r*cos (f x)) = _
    rw [chord,← Complex.reCLM_apply,← Complex.reCLM.intervalIntegral_comp_comm l]
    exact intervalIntegral.integral_congr fun x _ => by simp [direction,Complex.exp_re,Complex.exp_im]
  change (∫ x in (0:ℝ)..period, r*sin (f x)) = _
  rw [chord,← Complex.imCLM_apply,← Complex.imCLM.intervalIntegral_comp_comm l]
  exact intervalIntegral.integral_congr fun x _ => by simp [direction,Complex.exp_re,Complex.exp_im]

end

/-! ## Retain the angular barrier without a pre-existing global motion -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.GeometricRate
  RestartDuhamel.AngleRecovery
variable {r h t P D a b x y s : ℝ} {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ} {j : ℕ}

/-- A strict angular and energy barrier at the starting section. -/
structure Basin (P r : ℝ) (f : ℝ → ℝ) : Prop where
  pos : 0 < P
  radius : 0 < r
  fixed : chord r f = (P:ℂ)
  narrow : width f < π
  low : jetEn 1 f / r / 2 * P < barrier π

variable (p : PhasePath h θ) (u : 0 < r)

def sectionAt (t : ℝ) :=
  uniformSlice (metric_positive u θ t) (p.smooth t) (p.periodic t)

theorem width_cont : Continuous (fun t => (sectionAt p u t).span) := by
  apply peak_cont (g := fun t z => θ t z.1 - θ t z.2)
    (cell_compact.prod cell_compact) ⟨(0,0),left_mem,left_mem⟩
  exact (p.cont.comp (continuous_fst.prodMk continuous_snd.fst)).sub
    (p.cont.comp (continuous_fst.prodMk continuous_snd.snd))

theorem energy_cont : Continuous (fun t => (sectionAt p u t).energy) := by
  simp only [sectionAt,bending]
  exact ((p.en_cont 1).div (p.r_cont r) (fun t => (metric_positive u θ t).ne')).div_const _

theorem energy_at (i : t ∈ Ioo 0 h) :
    HasDerivAt (fun s => (sectionAt p u s).energy)
      (-(sectionAt p u t).loss * radiusFromPhase r θ t ^ 4) t := by
  simp only [sectionAt,bending,dissipation]
  apply ((p.bending_rate u i).div_const 2).congr_deriv
  have := metric_positive u θ t
  field_simp

include p in
theorem conserved (i : t ∈ Icc 0 h) :
    chord (radiusFromPhase r θ t) (θ t) = chord r (θ 0) := by
  simpa only [density,metric_launch,chord] using period_displacement (p.native r) i

theorem s_base (z : Basin P r (θ 0)) : (sectionAt p u 0).energy * P < barrier π := by
  rw [sectionAt,bending,metric_launch]
  exact z.low

theorem trapped_path (b : Basin P r (θ 0)) (k : 0 ≤ h) :
    Slice.Path (fun t => sectionAt p u (min t h)) P := by
  have geom (t : ℝ) (i : 0 ≤ t) :
      (sectionAt p u (min t h)).advance = P ∧ (sectionAt p u (min t h)).offset = 0 := by
    have m := displacement (metric_positive u θ (min t h)) (p.smooth (min t h)) (p.periodic (min t h))
    rw [conserved p ⟨le_min i k,min_le_right t h⟩,b.fixed,Complex.ofReal_re,
      Complex.ofReal_im] at m
    exact m
  refine ⟨fun t i => ⟨b.pos.trans_eq (geom t i).1.symm,(geom t i).2⟩,
    fun t i => (geom t i).1,((width_cont p u).comp (continuous_id.min continuous_const)).continuousOn,?_⟩
  intro t i
  rw [min_eq_left k]
  apply nonincrease (le_min i k) (energy_cont p u).continuousOn
  intro s j
  exact ⟨_,mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sectionAt p u s).loss_nn)
    (by positivity),energy_at p u ⟨j.1,j.2.trans_le (min_le_right ..)⟩⟩

end

/-! ## Uniform control at every time and on every finite extension -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.GeometricRate
  RestartDuhamel.AngleRecovery
variable {r h t P D a b x y s : ℝ} {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ} {j : ℕ}

structure Cap (P r D : ℝ) (f : ℝ → ℝ) : Prop extends Basin P r f where
  range : D ∈ Ico 0 π
  level : barrier D = jetEn 1 f / r / 2 * P

theorem Basin.cap (b : Basin P r f) : ∃ D, Cap P r D f := by
  have e : jetEn 1 f / r / 2 * P ∈ Icc (barrier 0) (barrier π) := by
    rw [barrier_zero]
    exact ⟨mul_nonneg (div_nonneg (div_nonneg (jetEn_nonneg _ _) b.radius.le) two_pos.le)
      b.pos.le,b.low.le⟩
  obtain ⟨D,k,m⟩ := intermediate_value_Icc pi_pos.le barrier_cont.continuousOn e
  exact ⟨D,b,⟨k.1,k.2.lt_of_ne fun j => b.low.ne (m.symm.trans (congrArg barrier j))⟩,m⟩

variable (w : Cap P r D (θ 0)) (p : PhasePath h θ)
theorem Cap.cosine (b : Cap P r D f) : 0 < cos (D/2) :=
  cos_pos_of_mem_Ioo ⟨by linarith [b.range.1,pi_pos],by linarith [b.range.2]⟩

include w p
theorem Cap.bounds (i : t ∈ Icc 0 h) :
    width (θ t) ≤ D ∧ P ≤ period * radiusFromPhase r θ t ∧
    period * radiusFromPhase r θ t ≤ P / cos (D/2) := by
  have k := i.1.trans i.2
  have z := trapped_path p w.radius w.toBasin k
  have inside : Slice.Inside (fun s => sectionAt p w.radius (min s h)) P := by
    constructor
    · rw [min_eq_left k]
      exact w.narrow
    rw [min_eq_left k]
    exact s_base p w.radius w.toBasin
  obtain ⟨B,j,v,d⟩ := z.trapped inside
  rw [min_eq_left k,sectionAt,bending,metric_launch] at v
  have eq := barrier_strict.injOn (Ico_subset_Icc_self j) (Ico_subset_Icc_self w.range)
    (v.trans w.level.symm)
  have o := d t i.1
  have b := z.fixed t i.1
  rw [min_eq_left i.2] at b
  rw [min_eq_left i.2,eq,sectionAt,perimeter] at o
  have l := (sectionAt p w.radius t).length_lower
  rw [b,sectionAt,perimeter] at l
  exact ⟨o.1,l,o.2⟩

theorem Cap.scale (i : t ∈ Icc 0 h) :
    P / period ≤ radiusFromPhase r θ t ∧
    radiusFromPhase r θ t ≤ P / cos (D/2) / period := by
  obtain ⟨_,m,l⟩ := w.bounds p i
  exact ⟨(div_le_iff₀ PhysicalModes.period_pos).mpr (by rw [mul_comm]; exact m),
    (le_div_iff₀ PhysicalModes.period_pos).mpr (by rw [mul_comm]; exact l)⟩

end

/-! ## Geometric energy decay and comparison of the two clocks -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.GeometricRate
  RestartDuhamel.AngleRecovery
variable {r h t P D a b x y s : ℝ} {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ} {j : ℕ}

variable (w : Cap P r D (θ 0)) (p : PhasePath h θ)
include w p

theorem Cap.loss (i : t ∈ Icc 0 h) :
    Slice.decay P D * (sectionAt p w.radius t).energy ≤ (sectionAt p w.radius t).loss := by
  have z := trapped_path p w.radius w.toBasin (i.1.trans i.2)
  have a := z.horizontal t i.1
  have b := z.fixed t i.1
  rw [min_eq_left i.2] at a b
  have v := (sectionAt p w.radius t).fixed_gap (D:=D) a (w.bounds p i).1 w.range.2
  rw [b] at v
  exact v

/-- The exponent uses physical time even though the variables of the
equation are the tangent angle and the native time. -/
theorem Cap.exp_bound (i : t ∈ Icc 0 h) :
    jetEn 1 (θ t) / radiusFromPhase r θ t ≤ jetEn 1 (θ 0) / r *
      exp (-Slice.decay P D * runTime r θ t) := by
  let c := Slice.decay P D
  let E := fun s => (sectionAt p w.radius s).energy
  have cont : Continuous (fun s => E s * exp (c * runTime r θ s)) :=
    (energy_cont p w.radius).mul (Real.continuous_exp.comp ((p.clock_cont r).const_mul _))
  have o : E t * exp (c * runTime r θ t) ≤ E 0 * exp (c * runTime r θ 0) := by
    apply nonincrease i.1 cont.continuousOn
    intro x a
    have j : x ∈ Ioo 0 h := ⟨a.1,a.2.trans_le i.2⟩
    refine ⟨_,?_,(energy_at p w.radius j).mul (((p.clock_rate r x).const_mul c).exp)⟩
    have v : c * E x ≤ (sectionAt p w.radius x).loss := w.loss p (Ioo_subset_Icc_self j)
    have y := mul_le_mul_of_nonneg_right v (show 0 ≤ radiusFromPhase r θ x ^ 4 *
      exp (c * runTime r θ x) by positivity)
    change -_ * _^4 * _ + E x * (_ * _) ≤ 0
    linarith only [y]
  simp only [E,sectionAt,bending,metric_launch,runTime_zero,mul_zero,exp_zero,mul_one] at o
  rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  unfold c at o
  linarith only [o]

theorem Cap.time (i : t ∈ Icc 0 h) :
    t * (P/period)^4 ≤ runTime r θ t ∧ runTime r θ t ≤ t * (P/cos (D/2)/period)^4 := by
  have m := ((p.r_cont r).pow 4).intervalIntegrable (μ:=volume) 0 t
  have l (x : ℝ) (j : x ∈ Icc 0 t) := w.scale p (t:=x) ⟨j.1,j.2.trans i.2⟩
  have q := intervalIntegral.integral_mono_on i.1
    (intervalIntegrable_const (c:=(P/period)^4)) m
    (fun x j => pow_le_pow_left₀ (div_nonneg w.pos.le PhysicalModes.period_pos.le) (l x j).1 4)
  have v := intervalIntegral.integral_mono_on i.1 m
    (intervalIntegrable_const (c:=(P/cos (D/2)/period)^4))
    (fun x j => pow_le_pow_left₀ (metric_positive w.radius θ x).le (l x j).2 4)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at q v
  exact ⟨q,v⟩

end

end AffineCell

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.AffineCell.perimeter
#print axioms MigrationGeometry.Carrier.AffineCell.bending
#print axioms MigrationGeometry.Carrier.AffineCell.dissipation
#print axioms MigrationGeometry.Carrier.AffineCell.displacement
#print axioms MigrationGeometry.Carrier.AffineCell.energy_at
#print axioms MigrationGeometry.Carrier.AffineCell.conserved
#print axioms MigrationGeometry.Carrier.AffineCell.trapped_path
#print axioms MigrationGeometry.Carrier.AffineCell.Basin.cap
#print axioms MigrationGeometry.Carrier.AffineCell.Cap.bounds
#print axioms MigrationGeometry.Carrier.AffineCell.Cap.scale
#print axioms MigrationGeometry.Carrier.AffineCell.Cap.loss
#print axioms MigrationGeometry.Carrier.AffineCell.Cap.exp_bound
#print axioms MigrationGeometry.Carrier.AffineCell.Cap.time
