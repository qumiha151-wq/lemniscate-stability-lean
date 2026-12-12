import SolitonClassification.BernoulliCubicUpper

noncomputable section
open Set Filter Real
open scoped Topology
namespace ClosedSimilarity.BernoulliComparison

variable {k v w θ x : ℝ → ℝ} {l r : ℝ}

private theorem wronskian_increases (lr : l < r) (dt : ∀ s, HasDerivAt θ (k s) s)
    (dk : ∀ s, HasDerivAt k (v s) s) (dv : ∀ s, HasDerivAt v (w s) s)
    (sm : StrictMonoOn θ (Icc l r))
    (force : ∀ s ∈ Ioo l r, 0 ≤ w s + 2 / 9 * k s ^ 3)
    (start : θ l = 0) (stop : θ r ≤ 3 * π / 2) :
    MonotoneOn (wronskian k v θ) (Icc l r) := by
  have d := wronskian_deriv dt dk dv
  have m := sm.monotoneOn
  apply monotoneOn_of_deriv_nonneg (convex_Icc l r) (continuous_iff_continuousAt.mpr
    (fun s => (d s).continuousAt)).continuousOn (fun s _ => (d s).differentiableAt.differentiableWithinAt)
  rw [interior_Icc]
  intro s hs
  have lo := m (left_mem_Icc.mpr lr.le) (Ioo_subset_Icc_self hs) hs.1.le
  have hi := m (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr lr.le) hs.2.le
  rw [(d s).deriv]
  exact mul_nonneg (force s hs)
    (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))

private theorem ratio_increases (lr : l < r) (dt : ∀ s, HasDerivAt θ (k s) s)
    (dk : ∀ s, HasDerivAt k (v s) s) (dv : ∀ s, HasDerivAt v (w s) s)
    (sm : StrictMonoOn θ (Icc l r))
    (force : ∀ s ∈ Ioo l r, 0 ≤ w s + 2 / 9 * k s ^ 3)
    (start : θ l = 0) (kl : k l = 0) (stop : θ r < 3 * π / 2) :
    MonotoneOn (ratio k θ) (Ioo l r) := by
  have m := wronskian_increases lr dt dk dv sm force start stop.le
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
  apply monotoneOn_of_deriv_nonneg (convex_Ioo l r)
    (fun s hs => (d s hs).continuousAt.continuousWithinAt)
  · rw [isOpen_Ioo.interior_eq]
    exact fun s hs => (d s hs).differentiableAt.differentiableWithinAt
  rw [isOpen_Ioo.interior_eq]
  intro s hs
  have h := m (left_mem_Icc.mpr lr.le) (Ioo_subset_Icc_self hs) hs.1.le
  rw [show wronskian k v θ l = 0 by simp [wronskian,kl,start]] at h
  rw [(d s hs).deriv]
  exact div_nonneg h (by positivity)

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


theorem reverse_displacement (lr : l < r) (dt : ∀ s, HasDerivAt θ (k s) s)
    (dk : ∀ s, HasDerivAt k (v s) s) (dv : ∀ s, HasDerivAt v (w s) s)
    (sm : StrictMonoOn θ (Icc l r))
    (force : ∀ s ∈ Ioo l r, 0 ≤ w s + 2 / 9 * k s ^ 3)
    (start : θ l = 0) (kl : k l = 0) (len : 3 * π / 4 < θ r) (stop : θ r < 3 * π / 2)
    (kn : ∀ s ∈ Ioo l r, 0 ≤ k s)
    (dx : ∀ s, HasDerivAt x (cos (θ r - θ s)) s) :
    x r < x l := by
  have tp := sm (left_mem_Icc.mpr lr.le) (right_mem_Icc.mpr lr.le) lr
  have cx := continuous_iff_continuousAt.mpr (fun s => (dx s).continuousAt)
  have ct := continuous_iff_continuousAt.mpr (fun s => (dt s).continuousAt)
  have range (s : ℝ) (hs : s ∈ Ioo l r) : 0 < θ s ∧ θ s < θ r := by
    have lo := sm (left_mem_Icc.mpr lr.le) (Ioo_subset_Icc_self hs) hs.1
    rw [start] at lo
    exact ⟨lo, sm (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr lr.le) hs.2⟩
  have short : π / 2 < θ r := by linarith [pi_pos]
  obtain ⟨c,hc,e⟩ := intermediate_value_Icc lr.le ct.continuousOn
    (show θ r - π/2 ∈ Icc (θ l) (θ r) from ⟨by linarith,by linarith [pi_pos]⟩)
  have cp : c ∈ Ioo l r :=
    ⟨lt_of_le_of_ne hc.1 (by rintro rfl; linarith), lt_of_le_of_ne hc.2 (by rintro rfl; linarith [pi_pos])⟩
  have ps (s : ℝ) (hs : s ∈ Ioo l r) : 0 < sin (2 * θ s / 3) := by
    obtain ⟨a,b⟩ := range s hs
    exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have rp : 0 ≤ ratio k θ c := by
    exact div_nonneg (kn c cp) (sqrt_pos.mpr (ps c cp)).le
  have anti := ratio_increases lr dt dk dv sm force start kl (by linarith [pi_pos])
  let g := fun s => ratio k θ c * x s - model θ (θ r) s
  have dg (s : ℝ) (hs : s ∈ Ioo l r) :
      HasDerivAt g ((ratio k θ c - ratio k θ s) * cos (θ r - θ s)) s := by
    apply (((dx s).const_mul _).sub (model_derivative dt (ps s hs))).congr_deriv
    ring
  have mg : AntitoneOn g (Icc l r) := by
    have cg : Continuous g := by unfold g model; fun_prop
    apply antitoneOn_of_deriv_nonpos (convex_Icc l r) cg.continuousOn
    · rw [interior_Icc]
      exact fun s hs => (dg s hs).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro s hs
    rw [(dg s hs).deriv]
    obtain ⟨a,b⟩ := range s hs
    rcases le_total c s with h|h
    · have t := sm.monotoneOn hc (Ioo_subset_Icc_self hs) h
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (anti cp hs h))
        (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩)
    have t := sm.monotoneOn (Ioo_subset_Icc_self hs) hc h
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (anti hs cp h))
      (cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [pi_pos]))
  have low := mg (left_mem_Icc.mpr lr.le) (right_mem_Icc.mpr lr.le) lr.le
  have h₀ : model θ (θ r) l = 0 := by simp [model,start]
  have he : model θ (θ r) r < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (by norm_num) (sqrt_pos.mpr (sin_pos_of_pos_of_lt_pi
      (by linarith) (by linarith [pi_pos]))))
      (cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [pi_pos]))
  dsimp only [g] at low
  rw [h₀] at low
  exact lt_of_mul_lt_mul_left (by linarith only [low,he] : ratio k θ c * x r < ratio k θ c * x l) rp



theorem reverse_returning_arc (lr : l < r) (dt : ∀ s, HasDerivAt θ (k s) s)
    (dk : ∀ s, HasDerivAt k (v s) s) (dv : ∀ s, HasDerivAt v (w s) s)
    (sm : StrictMonoOn θ (Icc l r)) (kn : ∀ s ∈ Ioo l r, 0 ≤ k s)
    (vr : v r < 0) (stop : θ r < 3 * π)
    (force : ∀ s ∈ Ioo l r, 0 ≤ w s + 2 / 9 * k s ^ 3)
    (start : θ l = 0) (kl : k l = 0) (kr : k r = 0)
    (dx : ∀ s, HasDerivAt x (cos (θ r / 2 - θ s)) s)
    (closed : x l = x r) :
    θ r = 3 * π / 2 ∧ ∀ s ∈ Ioo l r, w s + 2 / 9 * k s ^ 3 = 0 := by
  have tp := sm (left_mem_Icc.mpr lr.le) (right_mem_Icc.mpr lr.le) lr
  have upper : θ r ≤ 3 * π / 2 := by
    by_contra! short
    have ct := continuous_iff_continuousAt.mpr (fun s => (dt s).continuousAt)
    obtain ⟨m,hm,e⟩ := intermediate_value_Icc lr.le ct.continuousOn
      (show θ r / 2 ∈ Icc (θ l) (θ r) from ⟨by linarith,by linarith⟩)
    have lm := lt_of_le_of_ne hm.1 (by rintro rfl; linarith)
    have mr := lt_of_le_of_ne hm.2 (by rintro rfl; linarith)
    have left : StrictMonoOn θ (Icc l m) := sm.mono (Icc_subset_Icc le_rfl mr.le)
    have pos := reverse_displacement lm dt dk dv left
      (fun s h => force s ⟨h.1,h.2.trans mr⟩) start kl (by linarith) (by linarith)
      (fun s h => kn s ⟨h.1,h.2.trans mr⟩) (x := x) (by rw [e]; exact dx)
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
    have right : StrictMonoOn (fun t => θ r - θ (-t)) (Icc (-r) (-m)) := by
      intro a ha b hb ab
      have inside' (t : ℝ) (ht : t ∈ Icc (-r) (-m)) : -t ∈ Icc l r :=
        ⟨by linarith [ht.2],by linarith [ht.1]⟩
      have H := sm (inside' b hb) (inside' a ha) (neg_lt_neg ab)
      dsimp
      linarith
    have neg := reverse_displacement (neg_lt_neg mr) dt' dk' dv' right
      (fun s h => force _ (inside s h)) (by simp) (by simp [kr]) (by simp; linarith)
      (by simp; linarith) (fun s h => kn _ (inside s h)) dx'
    simp only [neg_neg] at neg
    linarith
  have w0 : wronskian k v θ l = 0 := by simp [wronskian, kl, start]
  have mono := wronskian_increases lr dt dk dv sm force start upper
  have eq : θ r = 3 * π / 2 := by
    by_contra ne
    have strict := lt_of_le_of_ne upper ne
    have hi : 0 < sin (2 * θ r / 3) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h := mono (left_mem_Icc.mpr lr.le) (right_mem_Icc.mpr lr.le) lr.le
    rw [w0,wronskian,kr] at h
    linarith [mul_neg_of_neg_of_pos vr hi]
  have wr : wronskian k v θ r = 0 := by
    rw [wronskian, eq, show 2 * (3 * π / 2) / 3 = π by ring, sin_pi, kr]
    ring
  refine ⟨eq,?_⟩
  intro s hs
  have ev : wronskian k v θ =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    have h₁ := mono (left_mem_Icc.mpr lr.le) (Ioo_subset_Icc_self ht) ht.1.le
    have h₂ := mono (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr lr.le) ht.2.le
    rw [w0] at h₁
    rw [wr] at h₂
    exact le_antisymm h₂ h₁
  have derivative := (wronskian_deriv dt dk dv s).unique
    ((hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq ev)
  have lo := sm (left_mem_Icc.mpr lr.le) (Ioo_subset_Icc_self hs) hs.1
  have hi := sm (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr lr.le) hs.2
  exact (mul_eq_zero.mp derivative).resolve_right
    (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'

end ClosedSimilarity.BernoulliComparison
#print axioms ClosedSimilarity.BernoulliComparison.reverse_returning_arc
