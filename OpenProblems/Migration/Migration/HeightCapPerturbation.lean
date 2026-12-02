import Migration.CurveKinematics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A full-range perturbation argument for two-time vertical support.
The terminal-map smoothing bound is an explicit analytic input. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace MigrationGeometry.HeightCap

private lemma power_loss (n : ℕ) {w : ℝ} (h0 : 0≤w) (h1 : w≤1) :
    1-w^n ≤ (n:ℝ)*(1-w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step := mul_le_mul_of_nonneg_right (pow_le_one₀ h0 h1 (n:=n))
      (sub_nonneg.mpr h1)
    rw [pow_succ,Nat.cast_succ]
    nlinarith only [ih,step]

theorem lowered_height {y l H ε : ℝ} {n : ℕ} (gap : l < H)
    (lo : l ≤ y) (hi : y ≤ H) (pos : 0 ≤ ε) (small : ε*n ≤ H-l) :
    y-ε*((y-l)/(H-l))^n ≤ H-ε := by
  let w := (y-l)/(H-l)
  have width:=sub_pos.mpr gap
  have w0 : 0≤w := div_nonneg (sub_nonneg.mpr lo) width.le
  have w1 : w≤1 := (div_le_one width).mpr (by linarith)
  have key:=mul_le_mul_of_nonneg_left (power_loss n w0 w1) pos
  have mult:=mul_le_mul_of_nonneg_right small (sub_nonneg.mpr w1)
  have iden : (H-l)*w=y-l := by dsimp [w]; field_simp
  change y-ε*w^n ≤ H-ε
  nlinarith only [key,mult,iden]

theorem powers_have_small_mass {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {w : α → ℝ} (hw : Measurable w)
    (lo : ∀ x, 0≤w x) (hi : ∀ x, w x≤1) (thin : ∀ᵐ x ∂μ, w x<1) :
    Tendsto (fun n : ℕ => ∫ x, (w x^n)^2 ∂μ) atTop (𝓝 0) := by
  have lim := tendsto_integral_of_dominated_convergence (μ:=μ)
    (F:=fun n x => (w x^n)^2) (f:=fun _ => (0:ℝ)) (fun _ => (1:ℝ))
    (fun n => ((hw.pow_const n).pow_const 2).aestronglyMeasurable)
    (integrable_const 1)
    (fun n => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (pow_nonneg (lo x) n) (pow_le_one₀ (lo x) (hi x)))
    (by
      filter_upwards [thin] with x hx
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (lo x) hx).pow 2)
  simpa using lim

def deform {α : Type*} (f : α → ℂ) (w : α → ℝ) (n : ℕ) (ε : ℝ) (x : α) : ℂ :=
  f x - ((ε*w x^n : ℝ):ℂ)*Complex.I

theorem improve_supports {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (f : α → ℂ) (S : (α → ℂ) → α → ℂ)
    {l H m C η : ℝ} (gap : l<H) (eta : 0<η)
    (lo : ∀x,l≤(f x).im) (hi : ∀x,(f x).im≤H)
    (late : ∀x,m≤(S f x).im)
    (meas : Measurable fun x => (f x).im)
    (thin : ∀ᵐ x ∂μ, (f x).im<H)
    (smoothing : let w := fun x => ((f x).im-l)/(H-l)
      ∀ n : ℕ, ∃ t>0, ∀ ε∈Ioo 0 t, ∀ x,
        ‖S (deform f w n ε) x - S f x‖ ≤
          ε*(C*Real.sqrt (∫ y, (w y^n)^2 ∂μ))) :
    let w := fun x => ((f x).im-l)/(H-l)
    ∃ (n : ℕ), 1≤n ∧ ∃ t>0, ∀ ε∈Ioo 0 t,
      ε*n < H-l ∧ (∀ x,(deform f w n ε x).im ≤ H-ε) ∧
      (∀ x,m-ε*η < (S (deform f w n ε) x).im) := by
  let w := fun x => ((f x).im-l)/(H-l)
  have width:=sub_pos.mpr gap
  have w0 (x) : 0 ≤ w x := div_nonneg (sub_nonneg.mpr (lo x)) width.le
  have w1 (x) : w x ≤ 1 := (div_le_one width).mpr (by linarith [hi x])
  have wm : Measurable w := (meas.sub_const l).div_const _
  have wt : ∀ᵐ x ∂μ, w x<1 := by
    filter_upwards [thin] with x hx
    exact (div_lt_one width).mpr (by linarith)
  have mass:=powers_have_small_mass μ wm w0 w1 wt
  have cv : Tendsto (fun n : ℕ => C*Real.sqrt (∫ x, (w x^n)^2 ∂μ)) atTop (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp mass).const_mul C
  obtain ⟨n,hn,npos⟩ := ((cv.eventually_lt_const eta).and (eventually_ge_atTop 1)).exists
  obtain ⟨t,ht,step⟩ := smoothing n
  refine ⟨n,npos,min t ((H-l)/((n:ℝ)+1)),lt_min ht (div_pos width (by positivity)),?_⟩
  intro ε hε
  have ep := hε.1
  have et := hε.2.trans_le (min_le_left ..)
  have em : ε*((n:ℝ)+1)<H-l :=
    (lt_div_iff₀ (by positivity)).mp (hε.2.trans_le (min_le_right ..))
  have en : ε*n < H-l := by linarith
  refine ⟨en,?_,?_⟩
  · intro x
    have h:= lowered_height gap (lo x) (hi x) ep.le en.le
    simp only [deform,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero]
    exact h
  · intro x
    have h:= (Complex.abs_im_le_norm _).trans (step ε ⟨ep,et⟩ x)
    rw [Complex.sub_im] at h
    have lower := (abs_le.mp h).1
    have tiny := mul_lt_mul_of_pos_left hn ep
    change m-ε*η < (S (deform f w n ε) x).im
    change -(ε*(C*Real.sqrt (∫ y,(w y^n)^2 ∂μ))) ≤
      (S (deform f w n ε) x).im-(S f x).im at lower
    linarith [late x]

theorem strict_separation_of_weak_contact {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (f : α → ℂ) (S : (α → ℂ) → α → ℂ)
    {l H C : ℝ} (gap : l<H)
    (lo : ∀x,l≤(f x).im) (hi : ∀x,(f x).im≤H)
    (weak : ∀x,H≤(S f x).im)
    (meas : Measurable fun x => (f x).im)
    (thin : ∀ᵐ x ∂μ, (f x).im<H)
    (smoothing : let w := fun x => ((f x).im-l)/(H-l)
      ∀ n : ℕ, ∃ t>0, ∀ ε∈Ioo 0 t, ∀ x,
        ‖S (deform f w n ε) x - S f x‖ ≤
          ε*(C*Real.sqrt (∫ y, (w y^n)^2 ∂μ))) :
    let w := fun x => ((f x).im-l)/(H-l)
    ∃ (n : ℕ) (ε : ℝ), 0<ε ∧ ε*n < H-l ∧
      ∃ line : ℝ, (∀ x,(deform f w n ε x).im < line) ∧
        (∀ x,line < (S (deform f w n ε) x).im) := by
  obtain ⟨n,_,t,ht,step⟩ := improve_supports μ f S gap (show (0:ℝ)<1/2 by norm_num)
    lo hi weak meas thin smoothing
  obtain ⟨en,early,late⟩ := step (t/2) ⟨by linarith,by linarith⟩
  refine ⟨n,t/2,by linarith,en,H-3*t/8,?_,?_⟩
  · intro x; linarith [early x]
  · intro x; linarith [late x]

#print axioms improve_supports
#print axioms strict_separation_of_weak_contact
end MigrationGeometry.HeightCap
