module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! Moving space derivative and the oscillator energy of the rescaled flow.
The time-derivative assumptions are at fixed phase label, not fixed sigma.
The space curve in each slice is evaluated in the sigma coordinate. -/
public noncomputable section

open Filter Set
open scoped RealInnerProductSpace Topology
namespace FiveQuestions.Heat
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The commutator term is fixed by the speed constraint. -/
theorem density_rate {y u : E} {r d : ℝ} (hr : 0 < r) (hy : ‖y‖^2 = r)
    (h : 2 * ⟪y,u+(d/r) • y⟫ = d) : d = -2 * ⟪y,u⟫ := by
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hy,
       div_mul_cancel₀ _ hr.ne'] at h
  linarith

/-- Derive both identities for K from the rescaled velocity and the
    commutator, with actual one-dimensional time and space derivatives. -/
theorem oscillator {z y v w : ℝ → E} {r : ℝ → ℝ} {s t d : ℝ}
    (hz : ∀ x, HasDerivAt z (y x) x)
    (hy : ∀ x, HasDerivAt y (-z x - v x) x)
    (hv : DifferentiableAt ℝ v s)
    (hw : HasDerivAt w (v s) t) (hp : w t = z s)
    (hr : HasDerivAt r d t) (hrp : 0 < r t) (hρ : ‖y s‖^2 = r t)
    {Y : ℝ → E} (hY : HasDerivAt Y (deriv v s + (d / r t) • (y s)) t)
    (hYY : Y t = y s) (hn : ∀ x, ‖Y x‖^2 = r x) :
    let K := fun x => ‖z x‖^2 + ‖y x‖^2
    (∀ x, HasDerivAt K (-2 * ⟪y x, v x⟫) x) ∧
    HasDerivAt (fun x => ‖w x‖^2 + r x)
        (deriv (deriv K) s - 2 * ‖v s‖^2) t := by
  intro K
  have hf : ∀ x, HasDerivAt K (-2 * ⟪y x, v x⟫) x := by
    intro x
    have h := (hz x).norm_sq.add (hy x).norm_sq
    rw [inner_sub_right, inner_neg_right, real_inner_comm (z x) (y x)] at h
    convert h using 1
    <;> first | rfl | ring_nf
  refine ⟨hf, ?_⟩
  have ha : 2 * ⟪y s, deriv v s + (d / r t) • y s⟫ = d := by
    have h := hY.norm_sq
    rw [hYY, show (fun x => ‖Y x‖ ^ 2) = r from funext hn] at h
    exact h.unique hr
  have hd := density_rate hrp hρ ha
  have hk : deriv K = fun x => -2 * ⟪y x, v x⟫ := funext fun x => (hf x).deriv
  have hj := ((hy s).inner ℝ hv.hasDerivAt).const_mul (-2)
  have hu := hw.norm_sq.add hr
  rw [hp, hd] at hu
  rw [hk, hj.deriv, inner_sub_left, inner_neg_left, real_inner_self_eq_norm_sq]
  convert hu using 1
  <;> first | rfl | ring_nf

theorem at_left_max {f : ℝ → ℝ} {d a t : ℝ} (h : HasDerivAt f d t)
    (ht : a < t) (hm : ∀ x ∈ Icc a t, f x ≤ f t) : 0 ≤ d := by
  refine ge_of_tendsto h.tendsto_slope_zero_left ?_
  filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr ht)] with x hx
  have hu := hm (t + x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hx.2.le) (sub_nonpos.mpr hu)

theorem space_second {f : ℝ → ℝ} {x : ℝ} (hf : Differentiable ℝ f)
    (hm : ∀ y, f y ≤ f x) : deriv (deriv f) x ≤ 0 := by
  have hz : deriv f x = 0 := (show IsLocalMax f x from Eventually.of_forall hm).deriv_eq_zero
  by_contra! h
  have h₁ := differentiableAt_of_deriv_ne_zero h.ne'
  have h₂ := h₁.hasDerivAt.tendsto_slope_zero_right.eventually (lt_mem_nhds h)
  obtain ⟨δ, hδ, hδ'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h₂
  have hpos : StrictMonoOn f (Icc x (x+δ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hf.continuous.continuousOn
    rw [interior_Icc]
    intro u hu
    have h₃ := hδ' (show u-x ∈ Ioo (0:ℝ) δ by constructor <;> linarith [hu.1, hu.2])
    change 0 < (u-x)⁻¹ • (deriv f (x+(u-x)) - deriv f x) at h₃
    rw [add_sub_cancel, hz, sub_zero, smul_eq_mul] at h₃
    exact pos_of_mul_pos_right h₃ (inv_nonneg.mpr (sub_nonneg.mpr hu.1.le))
  have hlt : x < x+δ := lt_add_of_pos_right x hδ
  exact (hm _).not_gt (hpos ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt)

/-- Global comparison on a compact phase space. At every time we can
    use a different coordinate on the phase circle to test the Laplacian. -/
theorem heat_bound {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {K : ℝ → A → ℝ} {a b L : ℝ} (hab : a < b)
    (hc : ContinuousOn (fun p : ℝ × A => K p.1 p.2) (Icc a b ×ˢ univ))
    (hs : ∀ t ∈ Ioc a b, ∀ x, ∃ (f : ℝ → ℝ) (d : ℝ),
        Differentiable ℝ f ∧ f 0 = K t x ∧ (∀ s, ∃ y, f s = K t y) ∧
        HasDerivAt (fun u => K u x) d t ∧ d ≤ deriv (deriv f) 0)
    (h0 : ∀ x, K a x ≤ L) (x : A) : K b x ≤ L := by
  by_contra! hlarge
  let ε := (K b x - L) / (2 * (b-a))
  have hε : 0 < ε := div_pos (sub_pos.mpr hlarge) (by linarith)
  have hb : L < K b x - ε * (b-a) := by
    have h1 : ε * (b-a) = (K b x-L) / 2 := by
      unfold ε
      have hp := sub_pos.mpr hab
      field_simp
    linarith
  let G := fun p : ℝ × A => K p.1 p.2 - ε * (p.1-a)
  have hg : ContinuousOn G (Icc a b ×ˢ univ) :=
    hc.sub (continuousOn_const.mul (continuous_fst.continuousOn.sub continuousOn_const))
  have hbx : (b,x) ∈ Icc a b ×ˢ (univ : Set A) := ⟨⟨hab.le,le_rfl⟩, trivial⟩
  obtain ⟨⟨t,y⟩,hmem,hmax⟩ :=
    (isCompact_Icc.prod isCompact_univ).exists_isMaxOn ⟨_,hbx⟩ hg
  have ht : a < t := by
    have ha : a ≤ t := hmem.1.1
    rcases ha.eq_or_lt with heq | hlt
    · subst t
      have hx := hmax hbx
      change K b x - ε*(b-a) ≤ K a y - ε*(a-a) at hx
      rw [sub_self,mul_zero,sub_zero] at hx
      exact False.elim (hb.not_ge (hx.trans (h0 y)))
    · exact hlt
  have htb : t ≤ b := hmem.1.2
  obtain ⟨f,d,hf,hf0,hf1,hd,hle⟩ := hs t ⟨ht,htb⟩ y
  have hsec : deriv (deriv f) 0 ≤ 0 := by
    apply space_second hf
    intro s
    obtain ⟨z,hz⟩ := hf1 s
    rw [hz,hf0]
    have hz' := hmax (show (t,z) ∈ Icc a b ×ˢ (univ : Set A) from ⟨hmem.1,trivial⟩)
    exact (sub_le_sub_iff_right (ε*(t-a))).mp hz'
  have dG : HasDerivAt (fun u => G (u,y)) (d - ε*1) t :=
    hd.sub (((hasDerivAt_id' t).sub_const a).const_mul ε)
  have hleft := at_left_max dG ht (by
    intro r hr
    exact hmax (show (r,y) ∈ Icc a b ×ˢ (univ : Set A) from
      ⟨⟨hr.1,hr.2.trans htb⟩,trivial⟩))
  linarith

omit [InnerProductSpace ℝ E] in
theorem stationary {u : E} (d : ℝ) (h : d = d - 2*‖u‖^2) : u = 0 := by
  have hu : ‖u‖^2 = 0 := by linarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hu)

theorem period_loss {l : ℝ} (h : 0 < l) :
    l + l⁻¹ - 2 = (l-1)^2 / l := by
  field_simp
  ring

theorem step {M M₁ m a b E C k : ℝ} (hk : 0 ≤ k)
    (ha : M - a ≤ b) (he : a - m ≤ C*E)
    (hd : k*(b+C*E) ≤ M - M₁) :
    M₁-m ≤ (1-k)*(M-m) := by
  linarith only [hd, mul_le_mul_of_nonneg_left (show M-m ≤ b+C*E by linarith) hk]

theorem two_ends {M : ℝ → ℝ} {v : ℝ} (hm : Antitone M)
    (ha : Tendsto M atBot (𝓝 v)) (hb : Tendsto M atTop (𝓝 v)) (t : ℝ) :
    M t = v := by
  apply le_antisymm
  · exact ge_of_tendsto ha ((eventually_le_atBot t).mono fun _ hs => hm hs)
  · exact le_of_tendsto hb ((eventually_ge_atTop t).mono fun _ hs => hm hs)

/-- Optimal tilt in the ambient support bound. -/
theorem travel {u H d q : ℝ} (hq : 0 < q)
    (h : ∀ l : ℝ, u + l*d ≤ H + q*l^2 / 2) :
    u + d^2/(2*q) ≤ H := by
  have x := h (d/q)
  field_simp at x ⊢
  linarith only [x]


#print axioms density_rate
#print axioms oscillator
#print axioms at_left_max
#print axioms space_second
#print axioms heat_bound
#print axioms stationary
#print axioms period_loss
#print axioms step
#print axioms two_ends
#print axioms travel
end FiveQuestions.Heat
