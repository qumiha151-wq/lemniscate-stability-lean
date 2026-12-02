import SolitonClassification.StripTaylorSeries

noncomputable section
open Complex Metric Set Filter
open scoped Topology ENNReal NNReal
namespace ClosedSimilarity.CurvatureStrip

/-- The germ of a real function at the center is represented on a complex disk. -/
def RealDiskTrace (k : ℝ → ℝ) (t r : ℝ) : Prop :=
  ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (ball (t:ℂ) r) ∧
    ∀ᶠ (s:ℝ) in 𝓝 t, f (s:ℂ) = (k s:ℂ)

theorem localTrace_taylor_germ {f : ℂ → ℂ} {k : ℝ → ℝ} {t : ℝ}
    (af : AnalyticAt ℂ f (t:ℂ))
    (tr : ∀ᶠ (s:ℝ) in 𝓝 t, f (s:ℂ) = (k s:ℂ)) :
    HasFPowerSeriesAt f (realTaylorSeries k t) (t:ℂ) := by
  have jets (n : ℕ) : ∀ᶠ (s:ℝ) in 𝓝 t,
      iteratedDeriv n f (s:ℂ) = ((iteratedDeriv n k s:ℝ):ℂ) := by
    induction n with
    | zero => simpa using tr
    | succ n ih =>
      have allAn (m : ℕ) : AnalyticAt ℂ (iteratedDeriv m f) (t:ℂ) := by
        induction m with
        | zero => simpa using af
        | succ m hm => simpa only [iteratedDeriv_succ] using hm.deriv
      have an := allAn n
      have eq : (fun s : ℝ => iteratedDeriv n f (s:ℂ)) =ᶠ[𝓝 t]
          (fun s : ℝ => ((iteratedDeriv n k s:ℝ):ℂ)) := ih
      filter_upwards [eq.eventuallyEq_nhds,Complex.continuous_ofReal.continuousAt.tendsto.eventually
        an.eventually_analyticAt] with s h ak
      have dc := ak.differentiableAt.hasDerivAt.comp_ofReal
      have de := dc.congr_of_eventuallyEq h.symm
      have rr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s de
      change HasDerivAt (iteratedDeriv n k) (deriv (iteratedDeriv n f) (s:ℂ)).re s at rr
      simpa only [iteratedDeriv_succ] using de.unique rr.differentiableAt.hasDerivAt.ofReal_comp
  have at_t (n : ℕ) : iteratedDeriv n f (t:ℂ) = ((iteratedDeriv n k t:ℝ):ℂ) :=
    (show (fun s : ℝ => iteratedDeriv n f (s:ℂ)) =ᶠ[𝓝 t] (fun s : ℝ => ((iteratedDeriv n k s:ℝ):ℂ))
      from jets n).eq_of_nhds
  have eq : realTaylorSeries k t = .ofScalars ℂ (fun n => iteratedDeriv n f (t:ℂ) / (n.factorial:ℂ)) := by
    simp only [realTaylorSeries,at_t]
  rw [eq]
  exact af.hasFPowerSeriesAt

theorem RealDiskTrace.le_radius {k : ℝ → ℝ} {t r : ℝ} (rp : 0 < r)
    (tr : RealDiskTrace k t r) : ENNReal.ofReal r ≤ (realTaylorSeries k t).radius := by
  obtain ⟨f,af,real⟩:=tr
  have germ:=localTrace_taylor_germ (af _ (mem_ball_self rp)) real
  apply ENNReal.le_of_forall_nnreal_lt
  intro q hq
  by_cases h : 0 < q
  · have df : DifferentiableOn ℂ f (closedBall (t:ℂ) q) :=
      af.differentiableOn.mono (closedBall_subset_ball (ENNReal.coe_lt_ofReal.mp hq))
    have e:=df.hasFPowerSeriesOnBall h
    rw [← e.hasFPowerSeriesAt.eq_formalMultilinearSeries germ]
    exact e.r_le
  · simp [nonpos_iff_eq_zero.mp (le_of_not_gt h)]

theorem realDiskTrace_iff_radius {k : ℝ → ℝ} {t r : ℝ} (rp : 0 < r)
    (seed : ∃h : ℝ, 0 < h ∧ RealDiskTrace k t h) :
    RealDiskTrace k t r ↔ ENNReal.ofReal r ≤ (realTaylorSeries k t).radius := by
  refine ⟨RealDiskTrace.le_radius rp,?_⟩
  obtain ⟨h,hp,f,af,tr⟩ := seed
  intro rad
  let P := realTaylorSeries k t
  let g (z : ℂ) := P.sum (z-(t:ℂ))
  have pos : 0 < P.radius := (ENNReal.ofReal_pos.mpr rp).trans_le rad
  have series : HasFPowerSeriesOnBall g P (t:ℂ) P.radius := by
    simpa [g] using (P.hasFPowerSeriesOnBall pos).comp_sub (t:ℂ)
  have ag : AnalyticOnNhd ℂ g (ball (t:ℂ) r) := by
    rw [← eball_ofReal]
    exact series.analyticOnNhd.mono (eball_subset_eball rad)
  have eq : g =ᶠ[𝓝 (t:ℂ)] f :=
    ((hasFPowerSeriesAt_iff'.mp series.hasFPowerSeriesAt).and
       (hasFPowerSeriesAt_iff'.mp (localTrace_taylor_germ (af _ (mem_ball_self hp)) tr))).mono
       (fun _ e => e.1.unique e.2)
  exact ⟨g,ag,(Complex.continuous_ofReal.continuousAt.tendsto.eventually eq).and tr |>.mono
    (fun _ h => h.1.trans h.2)⟩

end ClosedSimilarity.CurvatureStrip
#print axioms ClosedSimilarity.CurvatureStrip.realDiskTrace_iff_radius
