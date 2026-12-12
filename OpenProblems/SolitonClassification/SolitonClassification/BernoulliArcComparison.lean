import SolitonClassification.AlignedTurning

noncomputable section
open Set Filter Real
open scoped Topology
namespace ClosedSimilarity.BernoulliComparison

variable {k v w θ x : ℝ → ℝ} {l r : ℝ}

private theorem angle_strict (_lr : l < r) (dt : ∀ s, HasDerivAt θ (k s) s)
    (kp : ∀ s ∈ Ioo l r, 0 < k s) : StrictMonoOn θ (Icc l r) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc l r) (continuous_iff_continuousAt.mpr
      (fun s => (dt s).continuousAt)).continuousOn
  rw [interior_Icc]
  intro s hs
  rw [(dt s).deriv]
  exact kp s hs

def wronskian (k v θ : ℝ → ℝ) (s : ℝ) : ℝ :=
  v s * sin (2 * θ s / 3) - k s ^ 2 / 3 * cos (2 * θ s / 3)

theorem wronskian_deriv (dt : ∀ s, HasDerivAt θ (k s) s) (dk : ∀ s, HasDerivAt k (v s) s)
    (dv : ∀ s, HasDerivAt v (w s) s) (s : ℝ) :
    HasDerivAt (wronskian k v θ) ((w s + 2 / 9 * k s ^ 3) * sin (2 * θ s / 3)) s := by
  have d := ((dt s).const_mul 2).div_const 3
  apply (((dv s).mul d.sin).sub ((((dk s).pow 2).div_const 3).mul d.cos)).congr_deriv
  simp only [Pi.pow_apply]
  ring

private theorem wronskian_decreases (lr : l < r) (dt : ∀ s, HasDerivAt θ (k s) s)
    (dk : ∀ s, HasDerivAt k (v s) s) (dv : ∀ s, HasDerivAt v (w s) s)
    (kp : ∀ s ∈ Ioo l r, 0 < k s)
    (force : ∀ s ∈ Ioo l r, w s + 2 / 9 * k s ^ 3 ≤ 0)
    (start : θ l = 0) (stop : θ r ≤ 3 * π / 2) :
    AntitoneOn (wronskian k v θ) (Icc l r) := by
  have d := wronskian_deriv dt dk dv
  have m := (angle_strict lr dt kp).monotoneOn
  apply antitoneOn_of_deriv_nonpos (convex_Icc l r) (continuous_iff_continuousAt.mpr
    (fun s => (d s).continuousAt)).continuousOn (fun s _ => (d s).differentiableAt.differentiableWithinAt)
  rw [interior_Icc]
  intro s hs
  have lo := m (left_mem_Icc.mpr lr.le) (Ioo_subset_Icc_self hs) hs.1.le
  have hi := m (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr lr.le) hs.2.le
  rw [(d s).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (force s hs)
    (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))

/-- The endpoint appears before the first positive zero of the model sine.
At equality the curvature solves the Bernoulli oscillator throughout. -/
theorem turn_bound (lr : l < r) (dt : ∀ s, HasDerivAt θ (k s) s)
    (dk : ∀ s, HasDerivAt k (v s) s) (dv : ∀ s, HasDerivAt v (w s) s)
    (kp : ∀ s ∈ Ioo l r, 0 < k s)
    (force : ∀ s ∈ Ioo l r, w s + 2 / 9 * k s ^ 3 ≤ 0)
    (start : θ l = 0) (kl : k l = 0) (kr : k r = 0) :
    θ r ≤ 3 * π / 2 ∧ (θ r = 3 * π / 2 → ∀ s ∈ Ioo l r, w s + 2 / 9 * k s ^ 3 = 0) := by
  have w0 : wronskian k v θ l = 0 := by simp [wronskian, kl, start]
  have end_value (s : ℝ) (e : θ s = 3 * π / 2) : wronskian k v θ s = k s^2 / 3 := by
    rw [wronskian, e, show 2 * (3 * π / 2) / 3 = π by ring, sin_pi, cos_pi]
    ring
  have stop : θ r ≤ 3 * π / 2 := by
    by_contra! large
    obtain ⟨p,hp,e⟩ := intermediate_value_Icc lr.le (continuous_iff_continuousAt.mpr
      (fun s => (dt s).continuousAt)).continuousOn (show 3 * π / 2 ∈ Icc (θ l) (θ r)
        from ⟨by linarith [pi_pos], large.le⟩)
    have lp : l < p := lt_of_le_of_ne hp.1 (by rintro rfl; linarith [pi_pos])
    have pr : p < r := lt_of_le_of_ne hp.2 (by rintro rfl; linarith)
    have m := wronskian_decreases lp dt dk dv (fun s h => kp s ⟨h.1,h.2.trans pr⟩)
      (fun s h => force s ⟨h.1,h.2.trans pr⟩) start e.le
    have hc := m (left_mem_Icc.mpr lp.le) (right_mem_Icc.mpr lp.le) lp.le
    rw [w0,end_value p e] at hc
    linarith [sq_pos_of_pos (kp p ⟨lp,pr⟩)]
  refine ⟨stop, ?_⟩
  intro e s hs
  have m := wronskian_decreases lr dt dk dv kp force start stop
  have eq : wronskian k v θ =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    have h₁ := m (left_mem_Icc.mpr lr.le) (Ioo_subset_Icc_self ht) ht.1.le
    have h₂ := m (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr lr.le) ht.2.le
    rw [w0] at h₁
    rw [end_value r e, kr] at h₂
    linarith
  have derivative := (wronskian_deriv dt dk dv s).unique
    ((hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq eq)
  have sm := angle_strict lr dt kp
  have lo := sm (left_mem_Icc.mpr lr.le) (Ioo_subset_Icc_self hs) hs.1
  have hi := sm (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr lr.le) hs.2
  exact (mul_eq_zero.mp derivative).resolve_right
    (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'


def ratio (k θ : ℝ → ℝ) (s : ℝ) : ℝ := k s / √(sin (2 * θ s / 3))

private theorem ratio_decreases (lr : l < r) (dt : ∀ s, HasDerivAt θ (k s) s)
    (dk : ∀ s, HasDerivAt k (v s) s) (dv : ∀ s, HasDerivAt v (w s) s)
    (kp : ∀ s ∈ Ioo l r, 0 < k s)
    (force : ∀ s ∈ Ioo l r, w s + 2 / 9 * k s ^ 3 ≤ 0)
    (start : θ l = 0) (kl : k l = 0) (stop : θ r < 3 * π / 2) :
    AntitoneOn (ratio k θ) (Ioo l r) := by
  have m := wronskian_decreases lr dt dk dv kp force start stop.le
  have sm := angle_strict lr dt kp
  have d (s : ℝ) (hs : s ∈ Ioo l r) :
      HasDerivAt (ratio k θ) (wronskian k v θ s / (√(sin (2 * θ s / 3)))^3) s := by
    have lo := sm (left_mem_Icc.mpr lr.le) (Ioo_subset_Icc_self hs) hs.1
    have hi := sm (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr lr.le) hs.2
    have p : 0 < sin (2 * θ s / 3) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have sp := sqrt_pos.mpr p
    have dr := (((dt s).const_mul 2).div_const 3).sin.sqrt p.ne'
    apply ((dk s).div dr sp.ne').congr_deriv
    rw [wronskian]
    field_simp
    ring_nf at p ⊢
    rw [sq_sqrt p.le]
  apply antitoneOn_of_deriv_nonpos (convex_Ioo l r)
    (fun s hs => (d s hs).continuousAt.continuousWithinAt)
  · rw [isOpen_Ioo.interior_eq]
    exact fun s hs => (d s hs).differentiableAt.differentiableWithinAt
  rw [isOpen_Ioo.interior_eq]
  intro s hs
  have h := m (left_mem_Icc.mpr lr.le) (Ioo_subset_Icc_self hs) hs.1.le
  rw [show wronskian k v θ l = 0 by simp [wronskian,kl,start]] at h
  rw [(d s hs).deriv]
  exact div_nonpos_of_nonpos_of_nonneg h (by positivity)

def model (θ : ℝ → ℝ) (b s : ℝ) : ℝ :=
  3 * √(sin (2 * θ s / 3)) * cos (b - θ s / 3)

private theorem model_derivative {b s : ℝ} (dt : ∀ s, HasDerivAt θ (k s) s)
    (p : 0 < sin (2 * θ s / 3)) :
    HasDerivAt (model θ b) (ratio k θ s * cos (b - θ s)) s := by
  have sp := sqrt_pos.mpr p
  have dr := (((dt s).const_mul 2).div_const 3).sin.sqrt p.ne'
  have dc := (((dt s).div_const 3).const_sub b).cos
  apply ((dr.const_mul 3).mul dc).congr_deriv
  rw [ratio, show b - θ s = (b - θ s / 3) - (2 * θ s / 3) by ring, Real.cos_sub (b - θ s / 3)]
  field_simp
  ring_nf at p ⊢
  rw [sq_sqrt p.le]
  ring


theorem displacement (lr : l < r) (dt : ∀ s, HasDerivAt θ (k s) s)
    (dk : ∀ s, HasDerivAt k (v s) s) (dv : ∀ s, HasDerivAt v (w s) s)
    (kp : ∀ s ∈ Ioo l r, 0 < k s)
    (force : ∀ s ∈ Ioo l r, w s + 2 / 9 * k s ^ 3 ≤ 0)
    (start : θ l = 0) (kl : k l = 0) (stop : θ r < 3 * π / 4)
    (dx : ∀ s, HasDerivAt x (cos (θ r - θ s)) s) :
    x l < x r := by
  have sm := angle_strict lr dt kp
  have tp := sm (left_mem_Icc.mpr lr.le) (right_mem_Icc.mpr lr.le) lr
  have cx := continuous_iff_continuousAt.mpr (fun s => (dx s).continuousAt)
  have ct := continuous_iff_continuousAt.mpr (fun s => (dt s).continuousAt)
  have range (s : ℝ) (hs : s ∈ Ioo l r) : 0 < θ s ∧ θ s < θ r := by
    have lo := sm (left_mem_Icc.mpr lr.le) (Ioo_subset_Icc_self hs) hs.1
    rw [start] at lo
    exact ⟨lo, sm (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr lr.le) hs.2⟩
  by_cases short : θ r ≤ π / 2
  · have h : StrictMonoOn x (Icc l r) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc l r) cx.continuousOn
      rw [interior_Icc]
      intro s hs
      obtain ⟨a,b⟩ := range s hs
      rw [(dx s).deriv]
      exact cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
    exact h (left_mem_Icc.mpr lr.le) (right_mem_Icc.mpr lr.le) lr
  obtain ⟨c,hc,e⟩ := intermediate_value_Icc lr.le ct.continuousOn
    (show θ r - π/2 ∈ Icc (θ l) (θ r) from ⟨by linarith,by linarith [pi_pos]⟩)
  have cp : c ∈ Ioo l r :=
    ⟨lt_of_le_of_ne hc.1 (by rintro rfl; linarith), lt_of_le_of_ne hc.2 (by rintro rfl; linarith [pi_pos])⟩
  have ps (s : ℝ) (hs : s ∈ Ioo l r) : 0 < sin (2 * θ s / 3) := by
    obtain ⟨a,b⟩ := range s hs
    exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have rp : 0 < ratio k θ c := div_pos (kp c cp) (sqrt_pos.mpr (ps c cp))
  have anti := ratio_decreases lr dt dk dv kp force start kl (by linarith [pi_pos])
  let g := fun s => ratio k θ c * x s - model θ (θ r) s
  have dg (s : ℝ) (hs : s ∈ Ioo l r) :
      HasDerivAt g ((ratio k θ c - ratio k θ s) * cos (θ r - θ s)) s := by
    apply (((dx s).const_mul _).sub (model_derivative dt (ps s hs))).congr_deriv
    ring
  have mg : MonotoneOn g (Icc l r) := by
    have cg : Continuous g := by unfold g model; fun_prop
    apply monotoneOn_of_deriv_nonneg (convex_Icc l r) cg.continuousOn
    · rw [interior_Icc]
      exact fun s hs => (dg s hs).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro s hs
    rw [(dg s hs).deriv]
    obtain ⟨a,b⟩ := range s hs
    rcases le_total c s with h|h
    · have t := sm.monotoneOn hc (Ioo_subset_Icc_self hs) h
      exact mul_nonneg (sub_nonneg.mpr (anti cp hs h))
        (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩)
    have t := sm.monotoneOn (Ioo_subset_Icc_self hs) hc h
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (anti hs cp h))
      (cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [pi_pos]))
  have low := mg (left_mem_Icc.mpr lr.le) (right_mem_Icc.mpr lr.le) lr.le
  have h₀ : model θ (θ r) l = 0 := by simp [model,start]
  have he : 0 < model θ (θ r) r :=
    mul_pos (mul_pos (by norm_num) (sqrt_pos.mpr (sin_pos_of_pos_of_lt_pi
      (by linarith) (by linarith [pi_pos]))))
      (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith⟩)
  dsimp only [g] at low
  rw [h₀] at low
  exact lt_of_mul_lt_mul_left (by linarith only [low,he] : ratio k θ c * x l < ratio k θ c * x r) rp.le


/-- A positively curved arc that returns to its starting point satisfies the
Bernoulli equation if curvature acceleration is bounded above as stated.
Only closure of the projection along the middle tangent is needed. -/
theorem returning_arc (lr : l < r) (dt : ∀ s, HasDerivAt θ (k s) s)
    (dk : ∀ s, HasDerivAt k (v s) s) (dv : ∀ s, HasDerivAt v (w s) s)
    (kp : ∀ s ∈ Ioo l r, 0 < k s)
    (force : ∀ s ∈ Ioo l r, w s + 2 / 9 * k s ^ 3 ≤ 0)
    (start : θ l = 0) (kl : k l = 0) (kr : k r = 0)
    (dx : ∀ s, HasDerivAt x (cos (θ r / 2 - θ s)) s)
    (closed : x l = x r) :
    θ r = 3 * π / 2 ∧ ∀ s ∈ Ioo l r, w s + 2 / 9 * k s ^ 3 = 0 := by
  obtain ⟨bound,eq⟩ := turn_bound lr dt dk dv kp force start kl kr
  suffices e : θ r = 3 * π / 2 from ⟨e,eq e⟩
  by_contra ne
  have short := lt_of_le_of_ne bound ne
  have sm := angle_strict lr dt kp
  have tp := sm (left_mem_Icc.mpr lr.le) (right_mem_Icc.mpr lr.le) lr
  have ct := continuous_iff_continuousAt.mpr (fun s => (dt s).continuousAt)
  obtain ⟨m,hm,e⟩ := intermediate_value_Icc lr.le ct.continuousOn
    (show θ r / 2 ∈ Icc (θ l) (θ r) from ⟨by linarith,by linarith⟩)
  have lm := lt_of_le_of_ne hm.1 (by rintro rfl; linarith)
  have mr := lt_of_le_of_ne hm.2 (by rintro rfl; linarith)
  have pos := displacement lm dt dk dv (fun s h => kp s ⟨h.1,h.2.trans mr⟩)
    (fun s h => force s ⟨h.1,h.2.trans mr⟩) start kl (by linarith) (x := x) (by rw [e]; exact dx)
  have negarg (s : ℝ) : HasDerivAt (fun u : ℝ => -u) (-1) s := by
    convert! (hasDerivAt_id s).neg using 1
  have dt' (s : ℝ) : HasDerivAt (fun t => θ r - θ (-t)) (k (-s)) s := by
    apply (((dt (-s)).scomp s (negarg s)).const_sub _).congr_deriv
    simp
  have dk' (s : ℝ) : HasDerivAt (fun t => k (-t)) (-v (-s)) s := by
    apply ((dk (-s)).scomp s (negarg s)).congr_deriv
    simp
  have dv' (s : ℝ) : HasDerivAt (fun t => -v (-t)) (w (-s)) s := by
    apply (((dv (-s)).scomp s (negarg s)).neg).congr_deriv
    simp
  have dx' (s : ℝ) : HasDerivAt (fun t => -x (-t))
      (cos (θ r - θ (- -m) - (θ r - θ (-s)))) s := by
    apply (((dx (-s)).scomp s (negarg s)).neg).congr_deriv
    rw [neg_neg,e,show θ r - θ r / 2 - (θ r - θ (-s)) = -(θ r / 2 - θ (-s)) by ring,cos_neg]
    simp
  have inside (s : ℝ) (h : s ∈ Ioo (-r) (-m)) : -s ∈ Ioo l r :=
    ⟨by linarith [h.2], by linarith [h.1]⟩
  have neg := displacement (neg_lt_neg mr) dt' dk' dv' (fun s h => kp _ (inside s h))
    (fun s h => force _ (inside s h)) (by simp) (by simp [kr]) (by simp; linarith) dx'
  simp only [neg_neg] at neg
  linarith

end ClosedSimilarity.BernoulliComparison
#print axioms ClosedSimilarity.BernoulliComparison.returning_arc
