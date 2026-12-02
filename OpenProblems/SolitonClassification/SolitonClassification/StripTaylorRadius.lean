import SolitonClassification.StripTaylorSeries

noncomputable section
open Complex Set Filter Metric
open scoped Topology ENNReal NNReal
namespace ClosedSimilarity.CurvatureStrip

/-- A non-meromorphic boundary germ directly above the real expansion center
bounds the disk of convergence of the real curvature Taylor series. -/
theorem taylor_radius_at_obstruction {k:ℝ→ℝ} {H:ℝ} (hp:0<H) {f:ℂ→ℂ}
    (r:Represents k H f) (hol:AnalyticOnNhd ℂ f (strip H)) (t:ℝ)
    (bad:¬∃g:ℂ→ℂ,MeromorphicAt g (⟨t,H⟩:ℂ) ∧
      g=ᶠ[𝓝[strip H] (⟨t,H⟩:ℂ)] f) :
    (realTaylorSeries k t).radius=ENNReal.ofReal H := by
  apply le_antisymm _ (strip_le_taylor_radius r hol t)
  by_contra! gt
  let P:=realTaylorSeries k t
  let c:ℂ:=(t:ℂ)
  let w:ℂ:=⟨t,H⟩
  obtain ⟨q,qr,rq⟩:=ENNReal.lt_iff_exists_nnreal_btwn.mp gt
  have raw : H<(q:ℝ) := (ENNReal.ofReal_lt_coe_iff hp.le).mp qr
  have qp : (0:ℝ)<q:=hp.trans raw
  have ppos : 0<P.radius := (ENNReal.ofReal_pos.mpr hp).trans gt
  let g (u:ℂ):=P.sum (u-c)
  have gs : HasFPowerSeriesOnBall g P c P.radius := by
    simpa [g] using (P.hasFPowerSeriesOnBall ppos).comp_sub c
  have ag : AnalyticOnNhd ℂ g (ball c q) := by
    rw [←eball_coe]
    exact gs.analyticOnNhd.mono (eball_subset_eball rq.le)
  have cg : g=ᶠ[𝓝 c] f := by
    have a:=hasFPowerSeriesAt_iff'.mp gs.hasFPowerSeriesAt
    have b:=hasFPowerSeriesAt_iff'.mp (realTaylor_germ r t)
    exact (a.and b).mono (fun _ h=>h.1.unique h.2)
  have eq : EqOn g f (ball c q∩strip H) :=
    (ag.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
      (hol.mono inter_subset_right) (((convex_ball c q).inter (strip_convex H)).isPreconnected)
      ⟨mem_ball_self qp,by simpa [strip,c] using hp⟩ cg
  have diff : w-c=(H:ℂ)*I := by apply Complex.ext <;> simp [w,c]
  have wb : w∈ball c q := by
    rw [mem_ball,dist_eq_norm,diff,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos hp]
    exact raw
  apply bad
  refine ⟨g,(ag w wb).meromorphicAt,?_⟩
  exact ((show ∀ᶠ z in 𝓝 w,z∈ball c q from isOpen_ball.mem_nhds wb).filter_mono
    (nhdsWithin_le_nhds : 𝓝[strip H] w≤𝓝 w)).and eventually_mem_nhdsWithin |>.mono
      (fun _ hz=>eq hz)

theorem LocatedBoundary.exists_taylor_radius {k:ℝ→ℝ} {L C:ℝ} (bd:LocatedBoundary k L C) :
    ∃t∈Icc 0 L,(realTaylorSeries k t).radius=ENNReal.ofReal (sSup (widths k)) := by
  obtain ⟨H,t,f,eq,hp,_,ht,r,hol,bad⟩:=bd
  exact ⟨t,ht,eq ▸ taylor_radius_at_obstruction hp r hol t (bad _ (Or.inl rfl))⟩

end ClosedSimilarity.CurvatureStrip
#print axioms ClosedSimilarity.CurvatureStrip.LocatedBoundary.exists_taylor_radius
