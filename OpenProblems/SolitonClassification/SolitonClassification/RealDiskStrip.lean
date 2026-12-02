import SolitonClassification.SingleTaylorDiskCircle

noncomputable section
open Complex Set Filter Metric
open scoped Topology ENNReal
namespace ClosedSimilarity.CurvatureStrip
open CurvatureContinuation

/-- Holomorphic disks about all real centers with a common radius and one
real trace glue to a single holomorphic function on the open strip. -/
theorem glue_all_real_centered_disks {k : ℝ → ℝ} {H : ℝ} (hp : 0<H)
    (charts : ∀ t : ℝ, ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball (t:ℂ) H) ∧
      ∀ s : ℝ, (s:ℂ) ∈ ball (t:ℂ) H → g (s:ℂ) = (k s:ℂ)) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (strip H) ∧ ∀ s : ℝ, F (s:ℂ) = (k s:ℂ) := by
  classical
  choose g hol axis using charts
  have own {z : ℂ} (hz : z∈strip H) : z∈ball (z.re:ℂ) H := by
    have diff : z-(z.re:ℂ)=(z.im:ℂ)*I := by apply Complex.ext <;> simp
    rw [mem_ball,dist_eq_norm,diff,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs]
    exact hz
  have common {a b : ℝ} {z : ℂ} (aMem : z∈ball (a:ℂ) H) (bMem : z∈ball (b:ℂ) H) :
      g a z = g b z := by
    have project (t : ℝ) (ht : z∈ball (t:ℂ) H) : (z.re:ℂ) ∈ ball (t:ℂ) H := by
      rw [mem_ball,isometry_ofReal.dist_eq,Real.dist_eq]
      rw [mem_ball,dist_eq_norm] at ht
      simpa only [sub_re,ofReal_re] using (abs_re_le_norm (z-(t:ℂ))).trans_lt ht
    have wa := project a aMem
    have wb := project b bMem
    have eq : g a =ᶠ[𝓝 (z.re:ℂ)] g b := by
      apply ((hol a _ wa).frequently_eq_iff_eventually_eq (hol b _ wb)).mp
      by_contra! no
      have near : ∀ᶠ w in 𝓝 (z.re:ℂ), w∈ball (a:ℂ) H ∩ ball (b:ℂ) H :=
        (isOpen_ball.inter isOpen_ball).mem_nhds ⟨wa,wb⟩
      obtain ⟨s,ne,inside⟩ := ((real_axis_punctured z.re).eventually
        (no.and (near.filter_mono nhdsWithin_le_nhds))).exists
      exact ne ((axis a s inside.1).trans (axis b s inside.2).symm)
    exact ((hol a).mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
      ((hol b).mono inter_subset_right) (((convex_ball _ _).inter (convex_ball _ _)).isPreconnected)
      ⟨wa,wb⟩ eq ⟨aMem,bMem⟩
  let F := fun z : ℂ => g z.re z
  refine ⟨F,?_,fun s => axis s s (mem_ball_self hp)⟩
  intro z hz
  have near : ∀ᶠ w in 𝓝 z, w∈strip H ∩ ball (z.re:ℂ) H :=
    ((isOpen_strip H).inter isOpen_ball).mem_nhds ⟨hz,own hz⟩
  exact (analyticAt_congr (near.mono (fun w hw => common (own hw.1) hw.2))).mpr (hol z.re _ (own hz))

theorem strip_of_all_real_taylor_radii {k : ℝ → ℝ} {H h : ℝ} {v : ℂ → ℂ}
    (hp : 0<H) (rv : Represents k h v) (rad : ∀ t, ENNReal.ofReal H ≤ (realTaylorSeries k t).radius) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (strip H) ∧ ∀ s : ℝ, F (s:ℂ) = (k s:ℂ) :=
  glue_all_real_centered_disks hp (fun t => taylor_real_disk hp rv (rad t))

end ClosedSimilarity.CurvatureStrip
namespace ClosedSimilarity.ClosedUnitFrenetCurve
open CurvatureStrip

/-- The actual real curvature Taylor radii at all real arclengths suffice
at the half-width two periods for the geometric circle conclusion. -/
theorem all_real_two_period_taylor_radii_circle (c : ClosedUnitFrenetCurve) (a b vx vy : ℝ)
    (law : ∀ s, c.positionForce s= -a*c.normalSupport s-b*c.tangentSupport s+
      vx*c.ty s-vy*c.tx s)
    (rad : ∀ t, ENNReal.ofReal (2*c.period) ≤ (realTaylorSeries c.k t).radius) :
    ∃ (K : ℝ) (O Z : ℂ), K≠0 ∧ Z≠0 ∧ (∀ s, c.k s=K) ∧
      ∀ s : ℝ, (c.x s:ℂ)+(c.y s:ℂ)*I=O+Z*exp (((K*s:ℝ):ℂ)*I) := by
  obtain ⟨p,hk⟩ := c.exists_centered_profile_with_curvature a b vx vy law
  obtain ⟨h,_,v,rv⟩ := physical_widths_nonempty p c.period_pos
  obtain ⟨F,af,rep⟩ := strip_of_all_real_taylor_radii (by linarith [c.period_pos]) (hk ▸ rv) rad
  exact c.holomorphic_two_periods_circle a b vx vy law af rep

end ClosedSimilarity.ClosedUnitFrenetCurve
#print axioms ClosedSimilarity.CurvatureStrip.strip_of_all_real_taylor_radii
#print axioms ClosedSimilarity.ClosedUnitFrenetCurve.all_real_two_period_taylor_radii_circle
