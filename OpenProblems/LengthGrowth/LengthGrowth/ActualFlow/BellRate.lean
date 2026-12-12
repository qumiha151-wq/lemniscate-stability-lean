import LengthGrowth.ActualFlow.ScaleJets

/-! Pull the length derivative of the cutoff back to the fixed argument
4*x/L. The remaining profile factor and its first derivative are both
exponentially small on this support. -/

noncomputable section
open Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000

variable {L b c x M : ℝ}

theorem stretch_tail {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hM : 0 ≤ M)
    (h₀ : ∀ s : ℝ, 0 ≤ s → |f s| ≤ M * Real.exp (-(1/8)*s))
    (h₁ : ∀ s : ℝ, 0 ≤ s → |deriv f s| ≤ M * Real.exp (-(1/8)*s))
    (hL : 2 ≤ L) (hb : |b| ≤ 1/2) (hc : |c| ≤ 1/2)
    (hx : x ∈ Icc 0 L) (hx' : L/8 ≤ x) :
    |f (stretch L b*x)| ≤ M*Real.exp (1/128)*Real.exp (-(1/64)*L) ∧
    |f (stretch L b*x) - f (stretch L c*x)| ≤
      M*Real.exp (1/128)*Real.exp (-(1/64)*L)*|b-c| := by
  have hl : 1 ≤ L := by linarith
  let S := Ici ((L-1/2)/8)
  have hs {r : ℝ} (hr : |r| ≤ 1/2) : stretch L r*x ∈ S := by
    have hm := mul_le_mul_of_nonneg_left hx' (stretch_pos hl hr).le
    rw [mul_div_assoc',stretch_mul hl] at hm
    change (L-1/2)/8 ≤ _
    linarith [(abs_le.mp hr).1]
  have bound' {s : ℝ} (hy : s ∈ S) :
      0 ≤ s ∧ M * Real.exp (-(1/8)*s) ≤
        M*Real.exp (1/128)*Real.exp (-(1/64)*L) := by
    change (L-1/2)/8 ≤ s at hy
    rw [mul_assoc, ← Real.exp_add]
    exact ⟨by linarith, mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hM⟩
  have h := bound' (hs hb)
  refine ⟨(h₀ _ h.1).trans h.2,?_⟩
  have ht := (convex_Ici ((L-1/2)/8)).norm_image_sub_le_of_norm_deriv_le
    (fun y _ => hf.differentiable one_ne_zero y)
    (fun y hy => by rw [Real.norm_eq_abs]; exact (h₁ y (bound' hy).1).trans (bound' hy).2)
    (hs hc) (hs hb)
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (stretch_shift_diff hl hx b c) (by positivity))

def rateTail (a : Profile) (L b x : ℝ) :=
  rate (L+b) 1 (4*(stretch L b*x)) * (a.k (stretch L b*x)-1)

theorem rate_scaled (hL : 1 ≤ L) (hb : |b| ≤ 1/2) (x : ℝ) :
    rate (L+b) 1 (4*(stretch L b*x)) = rate L 1 (4*x) * (stretch L b)⁻¹ := by
  have hl := (zero_lt_one.trans_le hL).ne'
  have hm := (stretch_pos hL hb).ne'
  rw [← stretch_mul hL b,rate,rate,
    show 4*(stretch L b*x)/(stretch L b*L) = 4*x/L by field_simp]
  field_simp

theorem rateTail_estimate {a : Profile} (ha : Matching.Front a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L b c : ℝ}, 2 ≤ L → |b| ≤ 1/2 → |c| ≤ 1/2 →
      ∀ x ∈ Icc 0 L,
        |rateTail a L b x| ≤ C*Real.exp (-(1/64)*L) ∧
        |rateTail a L b x-rateTail a L c x| ≤ C*Real.exp (-(1/64)*L)*|b-c| := by
  obtain ⟨M,hM,hk⟩ := front_jet_decay ha
  have h₀ := hk 0 (by decide)
  have h₁ := hk 1 (by decide)
  rw [iteratedDeriv_zero] at h₀
  rw [iteratedDeriv_one] at h₁
  have hd : ContDiff ℝ 1 (fun y => a.k y-1) :=
    (contDiff_infty.mp a.smooth.1 1).sub contDiff_const
  have hbnd := bound_nonneg
  let D := M*Real.exp (1/128)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨6*(1+bound)*D,by positivity,?_⟩
  intro L b c hL hb hc x hx
  have hl : 1 ≤ L := by linarith
  simp only [rateTail,rate_scaled hl hb,rate_scaled hl hc]
  by_cases hx' : x ≤ L/8
  · rw [rate_out hl 1 (Or.inl (show 4*x ≤ 11*L/20 by linarith))]
    simp only [zero_mul,sub_zero,abs_zero]
    constructor <;> positivity
  obtain ⟨hp,hq⟩ := stretch_tail hd hM.le h₀ h₁ hL hb hc hx (le_of_not_ge hx')
  let r := rate L 1 (4*x)
  let y (d : ℝ) := a.k (stretch L d*x)-1
  let e := Real.exp (-(1/64)*L)
  have hr : |r| ≤ 1+bound := (rate_bound hl 1 (4*x)).trans (by
    rw [abs_one,one_mul]
    exact (div_le_self hbnd hl).trans (le_add_of_nonneg_left zero_le_one))
  have hrb {d : ℝ} (hs : |d| ≤ 1/2) : |r * (stretch L d)⁻¹| ≤ (1+bound)*2 := by
    rw [abs_mul]
    exact mul_le_mul hr (stretch_inv_bound hl hs) (abs_nonneg _) (by positivity)
  have hr' : |r * (stretch L b)⁻¹ - r * (stretch L c)⁻¹| ≤ (1+bound)*(4*|b-c|) := by
    rw [← mul_sub,abs_mul]
    exact mul_le_mul hr ((stretch_inv_diff hl hb hc).trans
      (mul_le_mul_of_nonneg_left (div_le_self (abs_nonneg _) hl) (by norm_num)))
      (abs_nonneg _) (by positivity)
  change |y b| ≤ D*e at hp
  change |y b-y c| ≤ D*e*|b-c| at hq
  change |r*(stretch L b)⁻¹*y b| ≤ 6*(1+bound)*D*e ∧
    |r*(stretch L b)⁻¹*y b-r*(stretch L c)⁻¹*y c| ≤ 6*(1+bound)*D*e*|b-c|
  have hde : 0 ≤ D*e := by unfold e; positivity
  constructor
  · rw [abs_mul]
    exact (mul_le_mul (hrb hb) hp (abs_nonneg _) (by positivity)).trans (by
      linarith only [mul_nonneg (show 0 ≤ 1+bound by positivity) hde])
  rw [show r*(stretch L b)⁻¹*y b-r*(stretch L c)⁻¹*y c =
      (r*(stretch L b)⁻¹-r*(stretch L c)⁻¹)*y b + r*(stretch L c)⁻¹*(y b-y c) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (r*(stretch L c)⁻¹)]
  exact (add_le_add (mul_le_mul hr' hp (abs_nonneg _) (by positivity))
    (mul_le_mul (hrb hc) hq (abs_nonneg _) (by positivity))).trans_eq (by ring)

#print axioms stretch_tail
#print axioms rate_scaled
#print axioms rateTail_estimate

end LengthGrowth.RotatingFront.Rows.Join
