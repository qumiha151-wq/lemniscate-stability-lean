import SolitonClassification.PeriodicRotationPitch
import SolitonClassification.LowBendingProfileRigidity
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open Set MeasureTheory
namespace ClosedSimilarity.CurvatureStrip

/-- Bounds on both similarity coefficients in the curvature and period scales
of a closed nonconstant profile, including arbitrary rotating profiles. -/
theorem profile_scales {a b : ℝ} (c : ClosedUnitFrenetCurve)
    (p : PeriodicSupportProfile a b c.period) (hk : p.k=c.k)
    (hn : ¬∃K,∀s,p.k s=K) {M : ℝ} (m0 : 0≤M)
    (bd : ∀s∈Icc 0 c.period, |p.k s|≤M) :
    1≤c.period*M ∧ |a|≤M^4 ∧ |b|≤c.period*M^5 := by
  let L:=c.period
  have lp : 0<L := c.period_pos
  have ap:=p.dilation_pos lp
  have integral : p.bending≤L*M^2 := by
    calc _ ≤ ∫ s in 0..L, M^2 := by
               apply intervalIntegral.integral_mono_on lp.le
                 ((p.continuous_k.pow 2).intervalIntegrable _ _)
                 (continuous_const.intervalIntegrable _ _)
               intro s hs
               change (p.k s)^2 ≤ M^2
               simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (p.k s)) (bd s hs) 2
         _ = _ := by simp
  have bend0:=p.bending_nonneg lp.le
  have hfloor := c.lowBendingCurve.sharp_energy_length
  change 2*Real.pi^2≤((∫s in 0..L,c.k s^2)/2)*L at hfloor
  rw [← hk] at hfloor
  change 2*Real.pi^2≤p.bending/2*L at hfloor
  have im:=mul_le_mul_of_nonneg_left integral lp.le
  have lm0 : 0≤L*M := mul_nonneg lp.le m0
  have base : 1≤L*M := by
    have sq : 1≤(L*M)^2 := by nlinarith only [hfloor,im,Real.pi_gt_three,sq_nonneg (Real.pi-3)]
    exact (sq_le_sq₀ zero_le_one lm0).mp (by simpa using sq)
  have lower:=p.bending_sq_lower ap lp.le
  have sqU:=pow_le_pow_left₀ bend0 integral 2
  have ac : a≤M^4 := by
    apply le_of_mul_le_mul_left (a:=L^2) _ (sq_pos_of_pos lp)
    nlinarith only [lower,sqU,mul_nonneg ap.le (sq_nonneg L)]
  have pitch:=p.rotation_pitch_sq_lt lp hn 0
  simp only [sub_zero] at pitch
  change 16*(b/a)^2<L*p.bending at pitch
  have rat : |b/a|≤L*M := by
    apply (sq_le_sq₀ (abs_nonneg _) lm0).mp
    rw [sq_abs]
    nlinarith only [pitch,im,sq_nonneg (b/a)]
  have bc : |b|≤L*M^5 := by
    calc |b| = |b/a| * a := by rw [abs_div,abs_of_pos ap,div_mul_cancel₀ _ ap.ne']
         _ ≤ (L*M)*M^4 := mul_le_mul rat ac ap.le lm0
         _ = _ := by ring
  exact ⟨base,by rwa [abs_of_pos ap],bc⟩

/-- A nonconstant support profile oscillates by at least its maximum absolute
curvature between two points of one full period. -/
theorem profile_oscillation {a b L : ℝ} (p : PeriodicSupportProfile a b L)
    (lp : 0<L) (hn : ¬∃K,∀s,p.k s=K) :
    ∃M:ℝ, 0≤M ∧ (∀s∈Icc 0 L,|p.k s|≤M) ∧
      ∃ x ∈ Icc 0 L, ∃ y ∈ Icc 0 L, M≤|p.k y-p.k x| := by
  obtain ⟨x,hx,maxi⟩:=isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr lp.le)
    p.continuous_k.abs.continuousOn
  refine ⟨|p.k x|,abs_nonneg _,fun _ hs=>maxi hs,x,hx,?_⟩
  have mixed:=p.both_curvature_excursions_of_period lp hn
  have rms:=p.curvatureRMS_pos (p.dilation_pos lp) lp
  rcases le_or_gt 0 (p.k x) with kpos|kneg
  · obtain ⟨t,ht⟩:=mixed.1
    obtain ⟨y,hy,eq⟩:=p.periodic_k.exists_mem_Ico₀ lp t
    rw [eq] at ht
    refine ⟨y,⟨hy.1,hy.2.le⟩,?_⟩
    rw [abs_of_nonneg kpos,abs_of_nonpos (by linarith : p.k y-p.k x≤0)]
    linarith
  · obtain ⟨t,ht⟩:=mixed.2
    obtain ⟨y,hy,eq⟩:=p.periodic_k.exists_mem_Ico₀ lp t
    rw [eq] at ht
    refine ⟨y,⟨hy.1,hy.2.le⟩,?_⟩
    rw [abs_of_neg kneg,abs_of_nonneg (by linarith : 0≤p.k y-p.k x)]
    linarith

end ClosedSimilarity.CurvatureStrip
#print axioms ClosedSimilarity.CurvatureStrip.profile_scales
#print axioms ClosedSimilarity.CurvatureStrip.profile_oscillation
