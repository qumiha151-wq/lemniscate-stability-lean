import LengthGrowth.Winding.Orient
import LengthGrowth.Winding.Parameters

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Winding
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open Complex LengthGrowth.RotatingFront
variable {a : Profile} {K : ℝ → ℝ} {P : ℝ → ℂ} {C s : ℝ}

theorem RoundEnd.direction_gap (r : RoundEnd K P C) (hc : Continuous K)
    (hs : Peak P s) {q : ℝ} (hh : ∀ t : ℝ, 0 ≤ t → |(profile K P q t).re| < ‖P s‖) :
    ∃ b : ℝ, 1 < b ∧ b < ‖P s‖ ∧ ∀ t, 0 ≤ t → |(profile K P q t).re| ≤ b := by
  have ht : Tendsto (fun s : ℝ => C*Winding.tail s) atTop (𝓝 0) := by
    simpa using (tail_limits (L := id) tendsto_id).1.const_mul C
  obtain ⟨l,hl⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 (1/40) (by norm_num))
  have he : Continuous (fun t => |(profile K P q t).re|) :=
    (Complex.continuous_re.comp (r.profile_cont hc q)).abs
  obtain ⟨x,hx,h⟩ := (isCompact_Icc (a := (0:ℝ)) (b := max l 0)).exists_isMaxOn
    (nonempty_Icc.mpr (le_max_right _ _)) he.continuousOn
  refine ⟨max (41/40) |(profile K P q x).re|,lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt hs.above (hh _ hx.1),fun t ht => ?_⟩
  rcases le_total t (max l 0) with e|e
  · exact (h ⟨ht,e⟩).trans (le_max_right _ _)
  apply (abs_re_le_norm _).trans
  rw [profile_norm]
  apply le_trans _ (le_max_left _ _)
  have p := (r.tail t ht).trans_lt (hl t ((le_max_left ..).trans e))
  have u := norm_le_norm_sub_add (P t) (-I)
  rw [sub_neg_eq_add,norm_neg,Complex.norm_I] at u
  linarith only [p,u]

theorem late_phase {L : ℝ → ℝ} (hc : ContinuousOn L (Ici 0)) (hl : Tendsto L atTop atTop)
    (q : ℝ) : ∃ᶠ t in atTop, spin (-(L t)) = spin q := by
  rw [frequently_atTop]
  intro T
  let b := max T 0
  obtain ⟨n,hn⟩ := exists_nat_gt ((L b + q)/(2*Real.pi))
  have hn' := (div_lt_iff₀ (by positivity : 0 < 2*Real.pi)).mp hn
  let h := (n:ℝ)*(2*Real.pi) - q
  obtain ⟨t,ht,h₁⟩ := ((eventually_ge_atTop b).and
    (hl.eventually (eventually_ge_atTop h))).exists
  have he : h ∈ Icc (L b) (L t) := ⟨by unfold h; linarith only [hn'],h₁⟩
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc ht
    (hc.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (le_max_right _ _)))) he
  refine ⟨x,(le_max_left T 0).trans hx.1,?_⟩
  rw [e,show -h = q - n • (2*Real.pi) by unfold h; rw [nsmul_eq_mul]; ring]
  exact (spin_period.nsmul n).sub_eq q

/-- A physical copy can have arbitrary differentiable labels. The
extremal horizontal projection only uses the pointwise image. -/
structure Horizontal (r : ℝ) (X Y : ℝ → ℂ) : Prop where
  all : ∀ u, ∃ z ∈ Icc (0:ℝ) 1, |(Y u).re| / r = |(X z).re|
  attained : ∀ z ∈ Icc (0:ℝ) 1, ∃ u, |(Y u).re| / r = |(X z).re|

theorem Copies.horizontal {r : ℝ} {X Y : ℝ → ℂ} {u : ℝ → ℝ} (a : Copies X Y)
    (c : Change u) (hr : 0 < r) :
    Horizontal r X (fun t => (r:ℂ)*Y (u t)) := by
  have e (t : ℝ) : |((r:ℂ)*Y (u t)).re|/r = |(Y (u t)).re| := by
    simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,abs_mul,abs_of_pos hr]
    field_simp
  constructor
  · intro t
    rw [e]
    have p : Function.Periodic (fun z => |(Y z).re|) 2 :=
      fun z => by simp only [a.next,conj_re]
    obtain ⟨x,hx,h⟩ := p.exists_mem_Ico (by norm_num) (u t) 0
    rw [zero_add] at hx
    rcases le_total x 1 with low|high
    · exact ⟨x,⟨hx.1,low⟩,h.trans (by rw [a.first _ ⟨hx.1,low⟩])⟩
    exact ⟨2-x,⟨by linarith [hx.2],by linarith⟩,h.trans (by
      rw [a.second _ ⟨high,hx.2.le⟩,neg_re,abs_neg,conj_re])⟩
  · intro z hz
    obtain ⟨t,ht⟩ := c.reaches a.periodic z
    exact ⟨t,by rw [e,ht,a.first z hz]⟩

end LengthGrowth.Winding
#print axioms LengthGrowth.Winding.RoundEnd.direction_gap
#print axioms LengthGrowth.Winding.late_phase
#print axioms LengthGrowth.Winding.Copies.horizontal
