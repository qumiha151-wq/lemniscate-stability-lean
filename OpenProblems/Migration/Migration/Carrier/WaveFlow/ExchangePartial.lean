import Migration.Carrier.WaveFlow.InteriorPulse

/-! # Exchanging time with another derivative by two one-variable estimates -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace WaveFlow
namespace Slow
namespace Time
open Frequency
open scoped BoundedContinuousFunction

theorem affine_bound {f g : ℝ → ℝ} {I : Set ℝ} {x y a ε : ℝ} (s : Convex ℝ I)
    (d : ∀ t ∈ I, HasDerivAt f (g t) t) (b : ∀ t ∈ I, ‖g t-a‖≤ε)
    (hx : x∈I) (hy : y∈I) :
    ‖f y-f x-(y-x)*a‖ ≤ ε * ‖y-x‖ := by
  have h (t : ℝ) (i : t∈I) : HasDerivAt (fun r => f r-r*a) (g t-a) t := by
    apply ((d t i).sub ((hasDerivAt_id' t).mul_const a)).congr_deriv
    rw [one_mul]
  rw [show f y-f x-(y-x)*a = (f y-y*a)-(f x-x*a) by ring]
  exact s.norm_image_sub_le_of_norm_deriv_le (f:=fun r => f r-r*a)
    (fun t i => (h t i).differentiableAt) (fun t i => by rw [(h t i).deriv]; exact b t i) hx hy

theorem slope_bound {f g : ℝ → ℝ} {I : Set ℝ} {x y a ε : ℝ} (s : Convex ℝ I)
    (d : ∀ t ∈ I, HasDerivAt f (g t) t) (b : ∀ t ∈ I, ‖g t-a‖≤ε)
    (hx : x∈I) (hy : y∈I) (ne : y≠x) : ‖slope f x y-a‖ ≤ ε := by
  have p := sub_ne_zero.mpr ne
  rw [slope_def_field,div_sub' p,norm_div]
  exact (div_le_iff₀ (norm_pos_iff.mpr p)).mpr (affine_bound s d b hx hy)

/-- Only the derivative in the indicated order is assumed continuous. -/
theorem exchange {f g h k : ℝ → ℝ → ℝ} {t x : ℝ}
    (a : ∀ᶠ z : ℝ × ℝ in 𝓝 (t,x),
      HasDerivAt (fun u => f u z.2) (g z.1 z.2) z.1 ∧
      HasDerivAt (f z.1) (h z.1 z.2) z.2 ∧ HasDerivAt (g z.1) (k z.1 z.2) z.2)
    (c : ContinuousAt (fun z : ℝ × ℝ => k z.1 z.2) (t,x)) :
    HasDerivAt (fun u => h u x) (k t x) t := by
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε he
  have e : ∀ᶠ z : ℝ × ℝ in 𝓝 (t,x), ‖k z.1 z.2 - k t x‖ ≤ ε := by
    filter_upwards [c.eventually (Metric.ball_mem_nhds _ he)] with z hz
    exact (show ‖k z.1 z.2 - k t x‖ < ε by simpa only [Metric.mem_ball,dist_eq_norm] using hz).le
  obtain ⟨U,hU,V,hV,m⟩ := mem_nhds_prod_iff.mp (a.and e)
  obtain ⟨r,hr,w⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨s,hs,v⟩ := Metric.mem_nhds_iff.mp hV
  have i := Metric.mem_ball_self hr (x:=t)
  have j := Metric.mem_ball_self hs (x:=x)
  have b (t' : ℝ) (u : t'∈Metric.ball t r) (x' : ℝ) (z : x'∈Metric.ball x s) :=
    @m (t',x') ⟨w u,v z⟩
  filter_upwards [Metric.ball_mem_nhds t hr] with y hy
  have u := (b y hy x j).1.2.1.tendsto_slope
  have z := (b t i x j).1.2.1.tendsto_slope
  apply le_of_tendsto (((u.sub z).sub_const ((y-t)*k t x)).norm)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hs),self_mem_nhdsWithin]
    with q hq hne
  refine affine_bound (f:=fun w => slope (f w) x q) (g:=fun w => slope (g w) x q)
    (convex_ball t r) ?_ ?_ i hy
  · intro w hw
    simp only [slope_def_field]
    exact (((b w hw q hq).1.1).sub (b w hw x j).1.1).div_const _
  · intro w hw
    exact slope_bound (convex_ball x s) (fun z hz => (b w hw z hz).1.2.2)
      (fun z hz => (b w hw z hz).2) j hq hne

end Time
end Slow

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Time.exchange
