import SolitonClassification.Endpoint.Boundary

/-! # A geometric turn window implies one curvature sign -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
open Real
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Endpoint

/-- A condition just on total absolute curvature. -/
def Window (T : ℝ) : Prop := 15/8 ≤ (T/π)^2 ∧ (T/π)^2 ≤ 12/5

theorem window_of_band {T : ℝ} (hp : 0 < T) (l : (π/T)^2 ≤ 53/100)
    (u : (T/π)^2-9/4 ≤ 3/20) : Window T := by
  have e : (π/T)^2*(T/π)^2=1 := by
    have p := Real.pi_pos
    rw [←mul_pow]
    field_simp
  exact ⟨by linarith [mul_le_mul_of_nonneg_right l (sq_nonneg (T/π))],by linarith⟩

theorem sine_window {w : ℝ} (p : 0 < w) (l : 15/8 ≤ w^2) (h : w^2 ≤ 12/5) :
    9/10 ≤ |sin (w*π)| := by
  have v : 1.365 ≤ w := by nlinarith
  have u : w ≤ 1.55 := by nlinarith
  have i : |w*π-(π+π/2)| ≤ 0.44 := by
    rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_right v pi_pos.le,
      mul_le_mul_of_nonneg_right u pi_pos.le,pi_lt_d2]
  have j := pow_le_pow_left₀ (abs_nonneg _) i 2
  rw [sq_abs] at j
  have k := one_sub_sq_div_two_le_cos (x := w*π-(π+π/2))
  rw [cos_sub,cos_add,sin_add,cos_pi,sin_pi,cos_pi_div_two,sin_pi_div_two] at k
  linarith [neg_le_abs (sin (w*π))]

theorem Window.band {T : ℝ} (h : Window T) (hp : 0 < T) :
    Band (3-4*(T/π)^2/3) (T/π) := by
  have p := div_pos hp pi_pos
  exact ⟨by linarith [h.2],by linarith [h.1],p,by unfold X; ring,sine_window p h.1 h.2⟩

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

/-- A centered arc at the physical dilation rate. We impose no sign
or energy condition, only the window on the absolute turn. -/
structure Return {d₀ P : ℝ} (z : PeriodicSupportProfile d₀ 0 P) (l r : ℝ) : Prop where
  period : 0 < P
  lr : l < r
  kl : z.k l=0
  kr : z.k r=0
  pl : z.p l=0
  pr : z.p r=0
  ql : z.q l=0
  qr : z.q r=0
  win : Window (∫ s in l..r,|z.k s|)

namespace Return
variable {d₀ P l r : ℝ} {z : PeriodicSupportProfile d₀ 0 P} (h : Return z l r)
include h

theorem turn_pos : 0 < ∫ s in l..r,|z.k s| :=
  pi_pos.trans (z.centered_zero_cost h.period h.lr h.kl h.pl h.ql h.kr)

theorem turn_short : (∫ s in l..r,|z.k s|) < 2*π := by
  have i := (h.win.band h.turn_pos).turn
  rw [div_mul_cancel₀ _ pi_pos.ne'] at i
  linarith [pi_gt_three]

theorem nonzero (s : ℝ) (hs : s ∈ Ioo l r) : z.k s ≠ 0 := by
  intro k
  have u := z.centered_zero_cost h.period hs.1 h.kl h.pl h.ql k
  have v := z.zero_centered_cost h.period hs.2 k h.kr h.pr h.qr
  have a := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (z.continuous_k.abs.intervalIntegrable l s) (z.continuous_k.abs.intervalIntegrable s r)
  linarith only [u,v,a,h.turn_short]

theorem sign : (∀ s ∈ Ioo l r,0 < z.k s) ∨ (∀ s ∈ Ioo l r,z.k s < 0) := by
  by_cases e : ∀ s ∈ Ioo l r,0 < z.k s
  · exact .inl e
  push Not at e
  obtain ⟨u,hu,ku⟩ := e
  right
  intro v hv
  by_contra! kv
  obtain ⟨s,hs,k⟩ := isPreconnected_Ioo.intermediate_value hu hv z.continuous_k.continuousOn
    (show (0:ℝ) ∈ Icc (z.k u) (z.k v) from ⟨ku,kv⟩)
  exact h.nonzero s hs k

end Return

end ClosedSimilarity.Endpoint

namespace ClosedSimilarity.Endpoint

namespace Return
variable {d₀ P l r : ℝ} {z : PeriodicSupportProfile d₀ 0 P} (h : Return z l r)
include h

theorem choose_sign :
    ∃ σ : ℝ,σ^2=1 ∧ ∀ s ∈ Ioo l r,0 < σ*z.k s := by
  rcases h.sign with p|n
  · exact ⟨1,by norm_num,fun s hs => by rw [one_mul];exact p s hs⟩
  exact ⟨-1,by norm_num,fun s hs => by rw [neg_one_mul];exact neg_pos.mpr (n s hs)⟩

theorem oriented {σ : ℝ} (e : σ^2=1) (k : ∀ s ∈ Ioo l r,0 < σ*z.k s) :
    (∫ s in l..r,σ*z.k s)=∫ s in l..r,|z.k s| := by
  apply intervalIntegral.integral_congr_uIoo
  intro s hs
  rw [uIoo_of_lt h.lr] at hs
  change σ*z.k s=|z.k s|
  have i : |σ|=1 := by nlinarith [sq_abs σ,abs_nonneg σ]
  rw [←abs_of_pos (k s hs),abs_mul,i,one_mul]

theorem angle_inside {σ : ℝ} (k : ∀ s ∈ Ioo l r,0 < σ*z.k s)
    {θ : ℝ → ℝ} (d : ∀ s,HasDerivAt θ (σ*z.k s) s)
    (e : θ l=0) (s : ℝ) (hs : s ∈ Ioo l r) : θ s ∈ Ioo 0 (θ r) := by
  have c : Continuous θ := continuous_iff_continuousAt.mpr fun s => (d s).continuousAt
  have v : StrictMonoOn θ (Icc l r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) c.continuousOn
    rw [interior_Icc]
    intro t ht
    rw [(d t).deriv]
    exact k t ht
  have m := Ioo_subset_Icc_self hs
  exact ⟨e ▸ v (left_mem_Icc.mpr h.lr.le) m hs.1,v m (right_mem_Icc.mpr h.lr.le) hs.2⟩

end Return

end ClosedSimilarity.Endpoint

#print axioms ClosedSimilarity.Endpoint.window_of_band
#print axioms ClosedSimilarity.Endpoint.Window.band
#print axioms ClosedSimilarity.Endpoint.Return.nonzero
#print axioms ClosedSimilarity.Endpoint.Return.sign
#print axioms ClosedSimilarity.Endpoint.Return.choose_sign
#print axioms ClosedSimilarity.Endpoint.Return.oriented
#print axioms ClosedSimilarity.Endpoint.Return.angle_inside
