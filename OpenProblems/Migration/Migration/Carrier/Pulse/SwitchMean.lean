import Migration.Carrier.Pulse.CircleErrors

/-! # Global pulse trace and the positive cubic mean with a uniform fifth-order remainder -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Pulse

section
open WaveFlow WaveFlow.Slow
namespace Fold
variable {q x : ℝ}

theorem derivative_comp {f : ℝ → ℝ} (a : angle q ∈ Ioo 0 (π/2))
    (c : ContDiffAt ℝ ∞ f (angle q)) :
    deriv (f ∘ angle) =ᶠ[𝓝 q] fun y => orient q * deriv f (angle y) := by
  have d := (c.of_le (by simp : (1:ℕ∞ω)≤∞)).eventually (by simp)
  filter_upwards [angle_cont.continuousAt.eventually d,orient_locally a,
    angle_cont.continuousAt.eventually (isOpen_Ioo.eventually_mem a)] with y h i k
  exact (((h.differentiableAt one_ne_zero).hasDerivAt.comp y (derivative k)).deriv).trans
    (by rw [i,mul_comm])

theorem derivatives {f : ℝ → ℝ} (a : angle q ∈ Ioo 0 (π/2))
    (c : ContDiffAt ℝ ∞ f (angle q)) (j : ℕ) :
    |iteratedDeriv j (f ∘ angle) q| = |iteratedDeriv j f (angle q)| := by
  induction j generalizing f with
  | zero => simp
  | succ j ih =>
    have i : |orient q| = 1 := by
      have h := orient_sq q
      rcases sq_eq_one_iff.mp h with w|w <;> simp [w]
    rw [iteratedDeriv_succ',iteratedDeriv_succ',
      (derivative_comp a c).iteratedDeriv_eq,iteratedDeriv_const_mul_field,abs_mul,i,one_mul]
    exact ih (c.derivWithin (by simp))

end Fold
open WaveFlow WaveFlow.Slow WaveFlow.Slow.Diagonal Fold
namespace Family
variable (F : Family) {q l N t : ℝ}
open Auxiliary

theorem gain_at (a : |l|≤F.ε) (b : F.S.Side q) :
    ContDiffAt ℝ ∞ (F.S.gain l) q := by
  have v := F.S.valid (l:=l) (a.trans F.good.le) (interior_subset b.1)
  have e : F.S.gain l = fun y =>
      sin y * val (F.S.A.main (F.S.amp l y)) 0 0 := by
    funext y
    rw [Patch.gain,terminalHeight,terminal_mean]
    have g : val (F.S.A.main (F.S.amp l y)) 0 0 =
        Auxiliary.P (F.S.amp l y) (F.S.A.H (F.S.amp l y)) 0 0 := rfl
    rw [g,terminal]
    simp [initialShape]
  rw [e]
  have d : ContDiff ℝ ∞ (F.S.amp l) := contDiff_const.mul F.S.run.d
  have w := (v.2.1.of_le (by simp : ∞≤(ω:ℕ∞ω))).comp q (f:=F.S.amp l) d.contDiffAt
  exact contDiff_sin.contDiffAt.mul ((view (-0) 0).contDiff.contDiffAt.comp q w)

theorem trace_at (a : |l|≤F.ε) (b : F.S.Side q) :
    ContDiffAt ℝ ∞ (F.S.firstTrace l) q := by
  have v := (F.S.run.smooth (l:=l) (a.trans F.good.le) (interior_subset b.1)).1
  have w := v.comp q (f:=fun y => (l,y)) (contDiffAt_const.prodMk contDiffAt_id)
  exact contDiff_sin.contDiffAt.mul ((view (-0) 0).contDiff.contDiffAt.comp q
    (Law.heat.run.contDiff.contDiffAt.comp q w.fst))

theorem gain_smooth (a : |l|≤F.ε) : ContDiff ℝ ∞ (F.gain l) :=
  F.glue (fun q b => (F.gain_at a b.2).comp q (Fold.smooth b.1))
    (fun _ i => (F.absent i l 0 0).2.2.1)

theorem trace_smooth (a : |l|≤F.ε) : ContDiff ℝ ∞ (F.trace l) :=
  F.glue (fun q b => (F.trace_at a b.2).comp q (Fold.smooth b.1))
    (fun _ i => (F.absent i l 0 0).2.2.2)

end Family

end

/-! ## The exact switch and sharp spatial bounds at every order -/

section
open WaveFlow WaveFlow.Slow WaveFlow.Slow.Diagonal Fold
namespace Family
variable (F : Family) {q l N t : ℝ}

theorem at_switch {n : ℕ} (e : Even n) (l q : ℝ) :
    F.y l n 0 q = (n:ℝ)⁻¹*l*sin q*F.A.shape q*initialShape (n*q) +
      (n:ℝ)⁻¹*F.gain l q + (n:ℝ)⁻¹^2*F.trace l q := by
  rw [y,F.good.at_switch,Fold.pulse e,gain,trace,
    mul_assoc _ (sin q),F.A.scaled,← mul_assoc]

theorem cubic_eq (l q : ℝ) : F.S.cubic l (angle q) = l^3/6 * F.A.weight q := by
  rw [Patch.cubic,F.good.shape,F.A.weight_eq]
  ring

theorem fifth (j : ℕ) : ∃ C : ℝ, 0<C ∧ ∀ l : ℝ, |l|≤F.ε → ∀ q : ℝ,
    |iteratedDeriv j (fun x => F.gain l x - l^3/6 * F.A.weight x) q| ≤ C * |l|^5 := by
  obtain ⟨C,c,u⟩ := F.good.gain_bound j
  refine ⟨C,c,fun l hl q => ?_⟩
  by_cases i : angle q∈F.A.K
  · have v : ContDiff ℝ ∞ (F.S.cubic l) :=
      ((contDiff_const.mul contDiff_sin).mul (F.S.run.d.pow 3)).div_const 6
    have w := Fold.derivatives (F.A.inside i)
      ((F.gain_at hl (F.good.side _ i)).sub v.contDiffAt) j
    simp only [gain,←F.cubic_eq]
    exact w.trans_le (u l hl _ i)
  · have a : (fun x => F.gain l x - l^3/6 * F.A.weight x) =ᶠ[𝓝 q] fun _ => (0:ℝ) := by
      filter_upwards [F.A.absent i] with y hy
      simp [F.A.weight_eq,F.A.off _ hy,(F.absent hy l 0 0).2.2.1]
    simp only [a.iteratedDeriv_eq j,iteratedDeriv_const,ite_self,abs_zero]
    positivity

theorem trace_size (j : ℕ) : ∃ C : ℝ, 0<C ∧ ∀ l : ℝ, |l|≤F.ε → ∀ q : ℝ,
    |iteratedDeriv j (F.trace l) q| ≤ C * |l| := by
  obtain ⟨C,c,u⟩ := F.S.firstTrace_size j
  refine ⟨C,c,fun l hl q => ?_⟩
  by_cases i : angle q∈F.A.K
  · have b := F.good.side _ i
    exact (Fold.derivatives (F.A.inside i) (F.trace_at hl b) j).trans_le
      (u l (hl.trans F.good.le) _ (interior_subset b.1))
  · have a : F.trace l =ᶠ[𝓝 q] fun _ => (0:ℝ) :=
      (F.A.absent i).mono fun _ hy => (F.absent hy l 0 0).2.2.2
    simp only [a.iteratedDeriv_eq j,iteratedDeriv_const,ite_self,abs_zero]
    positivity

end Family

end

/-! ## Positive mean displacement follows from the fifth-order bound -/

section
open WaveFlow WaveFlow.Slow WaveFlow.Slow.Diagonal Fold
namespace Family
variable (F : Family) {q l N t : ℝ}

theorem switch_symm (l : ℝ) : Symmetry (F.gain l) ∧ Symmetry (F.trace l) :=
  ⟨Symmetry.fold _,Symmetry.fold _⟩

theorem mean_remainder : ∃ C : ℝ, 0<C ∧ ∀ l : ℝ, |l|≤F.ε →
    |Drift.avg (2*π) (F.gain l) - l^3/6 * F.A.m₀| ≤ C * |l|^5 := by
  obtain ⟨C,c,b⟩ := F.fifth 0
  refine ⟨C,c,fun l h => ?_⟩
  have g := (F.gain_smooth h).continuous
  have w : Continuous (fun q => l^3/6 * F.A.weight q) :=
    continuous_const.mul (continuous_sin.mul (F.A.shape_smooth.continuous.pow 3))
  have i := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=2*π) (C:=C*|l|^5) (f:=fun q => F.gain l q - l^3/6 * F.A.weight q)
    (fun x _ => by simpa using b l h x)
  have p : 0<2*π := by positivity
  rw [Real.norm_eq_abs,sub_zero,abs_of_pos p,
    intervalIntegral.integral_sub (g.intervalIntegrable _ _) (w.intervalIntegrable _ _)] at i
  rw [Envelope.m₀,←Drift.avg_smul,Drift.avg,Drift.avg,←mul_sub,abs_mul,
    abs_of_pos (inv_pos.mpr p),inv_mul_le_iff₀ p,mul_comm (2*π)]
  exact i

theorem mean_gain : ∃ η : ℝ, 0<η ∧ η≤F.ε/2 ∧ ∀ l : ℝ, 0<l → l≤η →
    0 < l^3/12 * F.A.m₀ ∧ l^3/12 * F.A.m₀ ≤ Drift.avg (2*π) (F.gain l) := by
  obtain ⟨C,c,b⟩ := F.mean_remainder
  have m := F.A.mean_pos
  have p := F.good.pos
  refine ⟨min (F.ε/2) (Real.sqrt (F.A.m₀/12/C)),by positivity,min_le_left _ _,
    fun l hl h => ⟨by positivity,?_⟩⟩
  obtain ⟨a,i⟩ := le_min_iff.mp h
  have z := (abs_le.mp (b l (by rw [abs_of_pos hl]; linarith))).1
  rw [abs_of_pos hl] at z
  have w := (le_div_iff₀ c).mp ((Real.le_sqrt hl.le (by positivity)).mp i)
  linarith only [z,mul_le_mul_of_nonneg_left w (pow_nonneg hl.le 3)]

end Family

end

end Pulse

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Pulse.Fold.derivatives
#print axioms MigrationGeometry.Carrier.Pulse.Family.gain_smooth
#print axioms MigrationGeometry.Carrier.Pulse.Family.trace_smooth
#print axioms MigrationGeometry.Carrier.Pulse.Family.fifth
#print axioms MigrationGeometry.Carrier.Pulse.Family.at_switch
#print axioms MigrationGeometry.Carrier.Pulse.Family.trace_size
#print axioms MigrationGeometry.Carrier.Pulse.Family.mean_gain
#print axioms MigrationGeometry.Carrier.Pulse.Family.mean_remainder
