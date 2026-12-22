import Migration.Carrier.AffineCell.TrappedAngle
import Migration.ContinuationUnique

/-! # Global continuation and the physical clock for subcritical affine cells -/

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

def jetBound (P r D : ℝ) (f : ℝ → ℝ) :=
  max 1 ((jetEn 1 f / r) * (P / cos (D/2) / period))

def both (P r D : ℝ) (f : ℝ → ℝ) :=
  max (jetBound P r D f) (max (jetEn 2 f) (1024 * (jetBound P r D f)^7))

theorem both_large : 1 ≤ both P r D f :=
  (le_max_left ..).trans (le_max_left ..)

theorem Cap.jets (w : Cap P r D (θ 0)) (p : PhasePath h θ) (i : t ∈ Icc 0 h) :
    jetEn 1 (θ t) ≤ both P r D (θ 0) ∧ jetEn 2 (θ t) ≤ both P r D (θ 0) := by
  have first (s : ℝ) (j : s ∈ Icc 0 h) : jetEn 1 (θ s) ≤ jetBound P r D (θ 0) := by
    apply le_trans _ (le_max_right ..)
    apply le_trans _ (mul_le_mul_of_nonneg_left (w.scale p j).2
      (div_nonneg (jetEn_nonneg _ _) w.radius.le))
    exact p.bending_bound w.radius (by rw [div_mul_cancel₀ _ w.radius.ne']) j
  exact ⟨(first _ i).trans (le_max_left ..),
    (p.second_bound (le_max_left ..) first i).trans (le_max_right ..)⟩

variable (w : Cap P r D f) (v : Function.Periodic f period) (c : ContDiff ℝ ∞ f)
include w v c

/-- The step size depends only on the initial data and an upper bound
for the native time already used, never on the choice of solution. -/
theorem Cap.restart (k : 0 ≤ b) :
    ∃ δ, 0 < δ ∧ ∀ h : ℝ, 0 ≤ h → h ≤ b → ∀ θ, PhasePath h θ → θ 0 = f →
      ∃ ψ, PhasePath δ ψ ∧ ψ 0 = θ h := by
  let K := both P r D f
  have a : 1 ≤ K := both_large
  let L := ‖realData f v c‖ + spectrumCost K b
  obtain ⟨δ,p,z⟩ := uniform_launch (show 0 ≤ L from
    add_nonneg (norm_nonneg _) (spectrumCost_nonneg a k))
  refine ⟨δ,p,fun h j i θ d m => z (θ h) (d.periodic h) (d.smooth h) ?_⟩
  have u : Cap P r D (θ 0) := m.symm ▸ w
  have y := d.spectral_bound a (fun t l => by
    have e := u.jets d l
    rw [m] at e
    exact e) (t:=h) ⟨j,le_rfl⟩
  have q : realData (θ 0) (d.periodic 0) (d.smooth 0) = realData f v c := by subst f; rfl
  rw [q] at y
  apply y.trans
  exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_right i
    (forcingCost_nonneg a)) le_rfl)

theorem Cap.reach (b : ℝ) :
    ∃ h, 0 < h ∧ b < h ∧ ∃ θ, PhasePath h θ ∧ θ 0 = f := by
  obtain ⟨δ,p,z⟩ := w.restart v c (le_max_left 0 b)
  have empty : PhasePath 0 (fun _ => f) :=
    ⟨fun _ => c,fun _ => v,fun j => (smooth_jet c j).comp continuous_snd,
      fun t i => False.elim (lt_irrefl _ (i.1.trans i.2))⟩
  have iter (n : ℕ) : ∃ h, 0 < h ∧ (b < h ∨ n * δ ≤ h) ∧
      ∃ θ, PhasePath h θ ∧ θ 0 = f := by
    induction n with
    | zero =>
      obtain ⟨θ,m,e⟩ := z 0 le_rfl (le_max_left ..) _ empty rfl
      exact ⟨δ,p,.inr (by simpa using p.le),θ,m,e⟩
    | succ n ih =>
      obtain ⟨h,d,m,θ,g,e⟩ := ih
      rcases lt_or_ge b h with i|i
      · exact ⟨h,d,.inl i,θ,g,e⟩
      obtain ⟨ψ,q,l⟩ := z h d.le (i.trans (le_max_right ..)) θ g e
      obtain ⟨χ,o,u,_⟩ := g.splice q d p l.symm
      refine ⟨h+δ,add_pos d p,.inr ?_,χ,o,(u _ (left_mem_Icc.mpr d.le)).trans e⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      exact add_le_add (m.resolve_left i.not_gt) le_rfl
  obtain ⟨n,m⟩ := exists_nat_gt (b/δ)
  obtain ⟨h,d,i,o⟩ := iter n
  exact ⟨h,d,i.elim id ((div_lt_iff₀ p).mp m).trans_le,o⟩

end

/-! ## One global angle trajectory with conserved nonzero displacement -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.GeometricRate
  RestartDuhamel.AngleRecovery
variable {r h t P D a b x y s : ℝ} {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ} {j : ℕ}

/-- A single solution on the entire positive ray. The values at
negative times are only used to express continuity of spatial jets. -/
def Eternal (θ : ℝ → ℝ → ℝ) := ∀ h : ℝ, PhasePath h θ

theorem glue (l : ∀ T : ℝ, ∃ h, 0 < h ∧ T < h ∧ ∃ θ, PhasePath h θ ∧ θ 0 = f) :
    ∃ θ, Eternal θ ∧ θ 0 = f := by
  choose H a b F p e using l
  let q := fun t : ℝ => max 0 t
  let θ := fun t : ℝ => F t (q t)
  have m (t : ℝ) : q t ∈ Icc 0 (H t) :=
    ⟨le_max_left ..,max_le (a t).le (b t).le⟩
  have near (t : ℝ) : θ =ᶠ[𝓝 t] fun x => F t (q x) := by
    filter_upwards [gt_mem_nhds (b t)] with x i
    exact (p x).unique (p t) ((e x).trans (e t).symm) (m x)
      ⟨le_max_left ..,max_le (a t).le i.le⟩
  refine ⟨θ,fun h => ⟨fun t => (p t).smooth _,fun t => (p t).periodic _,?_,?_⟩,?_⟩
  · intro j
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have c := ((p z.1).joint j).comp
      ((continuous_const.max continuous_fst).prodMk continuous_snd :
        Continuous (fun u : ℝ × ℝ => (q u.1,u.2)))
    apply c.continuousAt.congr
    filter_upwards [continuousAt_fst.eventually (near z.1)] with x i
    exact congrArg (fun k => iteratedDeriv j k x.2) i.symm
  · intro t i x
    have d : θ =ᶠ[𝓝 t] F t := by
      filter_upwards [near t,lt_mem_nhds i.1] with s j l
      simpa only [q,max_eq_right l.le] using j
    rw [d.eq_of_nhds]
    exact ((p t).rate t ⟨i.1,b t⟩ x).congr_of_eventuallyEq
      (d.mono fun _ y => congrFun y x)
  simpa only [θ,q,max_self] using e 0

theorem Basin.global (w : Basin P r f) (v : Function.Periodic f period) (c : ContDiff ℝ ∞ f) :
    ∃ θ, Eternal θ ∧ θ 0 = f := by
  obtain ⟨D,k⟩ := w.cap
  exact glue (k.reach v c)

theorem Eternal.unique (p : Eternal θ) (z : Eternal ψ) (e : θ 0 = ψ 0) (i : 0 ≤ t) :
    θ t = ψ t :=
  (p t).unique (z t) e ⟨i,le_rfl⟩ ⟨i,le_rfl⟩

end

/-! ## A global physical clock with a differentiable inverse -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.GeometricRate
  RestartDuhamel.AngleRecovery
variable {r h t P D a x y s : ℝ} {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ} {j : ℕ}

/-- The clock is continued linearly to the left solely to give its inverse
a two-sided derivative at zero. No backward evolution is being asserted. -/
def clock (r : ℝ) (θ : ℝ → ℝ → ℝ) (s : ℝ) :=
  ∫ u in (0:ℝ)..s, radiusFromPhase r θ (max 0 u) ^ 4

theorem clock_after (i : 0 ≤ t) : clock r θ t = runTime r θ t := by
  refine intervalIntegral.integral_congr fun x j => ?_
  rw [uIcc_of_le i] at j
  rw [max_eq_right j.1]

theorem clock_before (i : t ≤ 0) : clock r θ t = t*r^4 := by
  have v : clock r θ t = ∫ _ in (0:ℝ)..t, r^4 := by
    refine intervalIntegral.integral_congr fun x j => ?_
    rw [uIcc_of_ge i] at j
    rw [max_eq_left j.2,metric_launch]
  rw [v,intervalIntegral.integral_const,smul_eq_mul,sub_zero]

variable (l : Eternal θ) (b : Basin P r (θ 0))
include l

theorem clock_rate (r t : ℝ) :
    HasDerivAt (clock r θ) (radiusFromPhase r θ (max 0 t)^4) t := by
  have a : Continuous (fun u => radiusFromPhase r θ (max 0 u)^4) :=
    (((l 0).r_cont r).comp (continuous_const.max continuous_id)).pow 4
  exact intervalIntegral.integral_hasDerivAt_right (a.intervalIntegrable _ _)
    a.stronglyMeasurable.stronglyMeasurableAtFilter a.continuousAt

include b

theorem onto : Function.Surjective (clock r θ) := by
  obtain ⟨D,w⟩ := b.cap
  have c : Continuous (clock r θ) :=
    continuous_iff_continuousAt.mpr fun t => (clock_rate l r t).continuousAt
  apply c.surjective
  · apply tendsto_atTop_mono' _ _
      (tendsto_id.atTop_mul_const (pow_pos (div_pos b.pos PhysicalModes.period_pos) 4))
    filter_upwards [eventually_ge_atTop (0:ℝ)] with s i
    rw [clock_after i]
    exact (w.time (l s) ⟨i,le_rfl⟩).1
  exact (tendsto_id.atBot_mul_const (pow_pos b.radius 4)).congr'
    ((eventually_le_atBot (0:ℝ)).mono fun _ i => (clock_before i).symm)

def physicalTime (l : Eternal θ) (b : Basin P r (θ 0)) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (clock r θ)
    (strictMono_of_deriv_pos fun t => (pow_pos (metric_positive b.radius θ (max 0 t)) 4).trans_eq
      (clock_rate l r t).deriv.symm) (onto l b)

theorem physicalTime_eq (i : 0 ≤ t) :
    physicalTime l b t = runTime r θ t := clock_after i

theorem physicalTime_zero : physicalTime l b 0 = 0 := by
  rw [physicalTime_eq l b le_rfl,runTime_zero]

theorem inverse_pos (i : 0 < t) : 0 < (physicalTime l b).symm t := by
  have v := (physicalTime l b).symm.strictMono i
  rw [show (physicalTime l b).symm 0 = 0 from (physicalTime l b).symm_apply_eq.mpr
    (physicalTime_zero l b).symm] at v
  exact v

theorem inverse_zero : (physicalTime l b).symm 0 = 0 := by
  exact (physicalTime l b).symm_apply_eq.mpr (physicalTime_zero l b).symm

theorem inverse_after (i : 0 ≤ t) :
    0 ≤ (physicalTime l b).symm t ∧ runTime r θ ((physicalTime l b).symm t) = t := by
  have v := (physicalTime l b).symm.monotone i
  rw [inverse_zero] at v
  exact ⟨v,(physicalTime_eq l b v).symm.trans (OrderIso.apply_symm_apply ..)⟩

theorem inverse_rate (i : 0 ≤ t) : HasDerivAt (physicalTime l b).symm
    (radiusFromPhase r θ ((physicalTime l b).symm t)^4)⁻¹ t := by
  have e := clock_rate l r ((physicalTime l b).symm t)
  rw [max_eq_right (inverse_after l b i).1] at e
  exact HasDerivAt.of_local_left_inverse (physicalTime l b).symm.continuous.continuousAt e
    (pow_ne_zero 4 (metric_positive b.radius θ _).ne')
    (Eventually.of_forall fun _ => (physicalTime l b).apply_symm_apply _)

end

end AffineCell

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.AffineCell.Cap.jets
#print axioms MigrationGeometry.Carrier.AffineCell.Cap.restart
#print axioms MigrationGeometry.Carrier.AffineCell.Cap.reach
#print axioms MigrationGeometry.Carrier.AffineCell.glue
#print axioms MigrationGeometry.Carrier.AffineCell.Basin.global
#print axioms MigrationGeometry.Carrier.AffineCell.Eternal.unique
#print axioms MigrationGeometry.Carrier.AffineCell.onto
#print axioms MigrationGeometry.Carrier.AffineCell.physicalTime_eq
#print axioms MigrationGeometry.Carrier.AffineCell.inverse_after
#print axioms MigrationGeometry.Carrier.AffineCell.inverse_rate
