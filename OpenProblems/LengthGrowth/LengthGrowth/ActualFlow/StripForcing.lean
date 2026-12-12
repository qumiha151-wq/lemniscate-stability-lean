import LengthGrowth.ActualFlow.StripDrift
import LengthGrowth.ActualFlow.StripProject

/-! The divergence form of the nonlinear terms loses one derivative
in the projection. The endpoint parities allow all further integrations
by parts, with constants uniform on a compact positive time interval. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a T : ℝ} {n : ℕ} {i j k m : Bool} {f g : ℝ → ℝ → ℝ}

private theorem strip_scalar {l N ξ : ℝ} (hl : 1 ≤ l) (hn : 1 ≤ N)
    (hx : 1 ≤ ξ) (hu : ξ ≤ 2*N) (a b : ℝ) :
    ((5/2)*l⁻¹^2*ξ*a + b)^2 ≤ (50*a^2 + 2*b^2)*N^2 := by
  let d := (5/2)*l⁻¹^2*ξ
  have h₁ := pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hl))
    (inv_le_one_of_one_le₀ hl) (n := 2)
  have h₂ : d ≤ 5*N := by
    have h := mul_le_mul_of_nonneg_right h₁ (zero_le_one.trans hx)
    unfold d
    linarith
  have hd : 0 ≤ d := by unfold d; positivity
  have hy := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd h₂ 2) (sq_nonneg a)
  have hz := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one hn 2) (sq_nonneg b)
  change (d*a+b)^2 ≤ _
  linarith only [sq_nonneg (d*a-b),hy,hz]


variable {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ} {R ω : ℝ} {l : ℝ → ℝ}

theorem UnitFlow.strip_forcing (h : UnitFlow R ω l W Q) (ha : 0 < a)
    (hw : Strip a T n true false (fun t => W t 0))
    (hp : Strip a T n false true (fun t => W t 1)) :
    modeBandBound l W a T (n+1) := by
  obtain ⟨hg,hj⟩ := h.strip_terms ha hw hp
  obtain ⟨A,hA,hc⟩ := hg.cos_bound
  obtain ⟨B,hB,hs⟩ := hj.sin_bound
  refine ⟨50*A+2*B,by positivity,?_⟩
  have hμ : volume.restrict (Ioc a T) ≤ half :=
    Measure.restrict_mono (show Ioc a T ⊆ Ioi 0 from fun _ hx => ha.trans hx.1) le_rfl
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_mono hμ h.mode_flux] with t ht he
  intro N hn I hu
  have hN := zero_lt_one.trans_le hn
  let u := fun i => modePair (modeFlux (W t)) (fun z => Real.cos (mode_freq i*z))
  let v := fun i => modePair (modeRest (l t) (W t)) (modeSin (mode_freq i))
  have hx := hc t (Ioc_subset_Icc_self ht) N hn I (fun i h => (hu i h).1)
  have hy := hs t (Ioc_subset_Icc_self ht) N hn I (fun i h => (hu i h).1)
  change N^(2*n)*(∑ i ∈ I,(u i)^2) ≤ A at hx
  change N^(2*n)*(∑ i ∈ I,(v i)^2) ≤ B at hy
  simp only [bandEnergy,pow_zero,one_mul,modeForce]
  refine le_trans (b := ∑ i ∈ I, (50*(u i)^2 + 2*(v i)^2)*N^2) ?_ ?_
  · apply Finset.sum_le_sum
    intro i hi
    rw [he _ (mode_freq_cos i)]
    exact strip_scalar (h.lower t) hn (mode_freq_ge i) (hu i hi).2 (u i) (v i)
  rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    le_div_iff₀ (by positivity : 0 < (N^(n+1))^2)]
  have hv : N^(2*n)*(50*(∑ i ∈ I,(u i)^2) + 2*(∑ i ∈ I,(v i)^2)) ≤ 50*A+2*B := by
    linarith only [hx,hy]
  have hd := mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ N^4)
  rw [pow_succ N n,mul_pow,← pow_mul, Nat.mul_comm n 2]
  linarith only [hd]

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.strip_forcing
