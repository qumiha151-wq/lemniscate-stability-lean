import LengthGrowth.Winding.Width

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Winding
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open Complex MeasureTheory
variable {K : ℝ → ℝ} {P : ℝ → ℂ} {C : ℝ}
variable {r L ε : ℝ → ℝ} {Z X T : ℝ → ℝ → ℂ} {k V : ℝ → ℝ → ℝ}

open LengthGrowth.RotatingFront

def Oscillation (r : ℝ → ℝ) (Z : ℝ → ℝ → ℂ) : Prop :=
  ∃ b d : ℝ, 1 < b ∧ b < d ∧
    (∃ᶠ t in atTop, ∀ u : ℝ, |(Z t u).re| / r t ≤ b) ∧
    (∃ᶠ t in atTop, ∃ u : ℝ, d ≤ |(Z t u).re| / r t)

theorem projection_error {l c e q : ℝ} {Y H : ℝ → ℂ} {k : ℝ → ℝ}
    (h : Approximation K P c l e k Y H) (hc : Continuous K)
    (hg : spin (-l) = spin q) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    abs (|(Y z).re| - |(profile K P q (l*z)).re|) ≤ tolerance c l e := by
  apply (abs_abs_sub_abs_le_abs_sub _ _).trans
  rw [← sub_re]
  apply (abs_re_le_norm _).trans
  have he := h.rotation hc hz
  rw [phase_shift K P (-l),hg,← phase_shift] at he
  exact he

/-- The normalized diameter converges, yet even one fixed horizontal
projection has two separated recurrent ranges. -/
theorem Family.oscillation {a : Profile}
    (g : Family a.k (body a) C r L ε Z X T k V) (ha : Matching.Front a)
    (hl : ContinuousOn L (Ici 0))
    (copy : ∀ t, 0 ≤ t → Horizontal (r t) (X t) (Z t)) :
    Oscillation r Z := by
  obtain ⟨s,hs⟩ := g.model.peak g.high
  obtain ⟨q,hq⟩ := unaligned ha g.model hs
  obtain ⟨b,hb,lt,low⟩ := g.model.direction_gap g.cont hs hq
  obtain ⟨p,hp⟩ := aligned a.k (body a) s
  let m := ‖body a s‖
  let δ := (m-b)/3
  have hδ : 0 < δ := by unfold δ m; linarith only [lt]
  have e : Tendsto (fun t => tolerance C (L t) (ε t)) atTop (𝓝 0) := by
    have ht := (tail_limits g.long).1.const_mul (8*C)
    simpa only [tolerance,mul_zero,add_zero] using
      ((g.small.const_mul 2).add ht).const_mul (C+1)
  have bound := (eventually_ge_atTop (0:ℝ)).and ((tendsto_order.mp e).2 δ hδ)
  refine ⟨b+δ,m-δ,by linarith only [hb,hδ],by unfold δ m; linarith only [lt],?_,?_⟩
  · apply ((late_phase hl g.long q).and_eventually bound).mono
    rintro t ⟨ht,h₀,hε⟩ u
    obtain ⟨z,hz,hv⟩ := (copy t h₀).all u
    rw [hv]
    have j := g.arc t h₀
    have w := (abs_le.mp (projection_error j g.cont ht hz)).2
    linarith only [hε,w,low _ (mul_nonneg j.pos.le hz.1)]
  · apply ((late_phase hl g.long p).and_eventually
      (bound.and (g.long.eventually (eventually_ge_atTop s)))).mono
    rintro t ⟨ht,⟨h₀,hε⟩,hv⟩
    have j := g.arc t h₀
    have hz : s / L t ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg hs.nonneg j.pos.le,(div_le_one j.pos).mpr hv⟩
    obtain ⟨u,hu⟩ := (copy t h₀).attained _ hz
    refine ⟨u,?_⟩
    have w := (abs_le.mp (projection_error j g.cont ht hz)).1
    rw [mul_div_cancel₀ _ j.pos.ne',hp,abs_of_nonneg (norm_nonneg _)] at w
    rw [hu]
    unfold m
    linarith only [hε,w]

end LengthGrowth.Winding
#print axioms LengthGrowth.Winding.projection_error
#print axioms LengthGrowth.Winding.Family.oscillation
