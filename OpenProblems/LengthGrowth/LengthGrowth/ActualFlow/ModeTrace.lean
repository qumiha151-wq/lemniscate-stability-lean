import LengthGrowth.ActualFlow.ModeCost
import LengthGrowth.ActualFlow.ModeInitial
import LengthGrowth.ActualFlow.ModeUniform
import LengthGrowth.ActualFlow.ModeForceSum

/-! The second-order trace is obtained on every positive compact time
window. The bounds are uniform in the choice of high-frequency band. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {u v : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {T R ω : ℝ} {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
variable {l : ℝ → ℝ}

variable {a : ℝ}

theorem UnitFlow.mode_majorant (h : UnitFlow R ω l W Q) (ha : 0 < a) (ht : a ≤ T) :
    ∃ B : ℕ → ℝ, Summable B ∧
      ∀ i, ∀ t ∈ Icc a T, |modeCost mode_freq W 2 i t| ≤ B i := by
  obtain ⟨s,hs,hs',hi⟩ := mode_good_time ha
    (h.mode_initial mode_freq mode_freq_ge mode_freq_cos mode_freq_injective)
  have hst := hs'.trans ht
  have hf := h.mode_force_sum mode_freq mode_freq_ge mode_freq_cos mode_freq_injective
    s T hs hst
  have hv : Summable (fun i => (1+(mode_freq i)^2)^0 *
      ∫ t in s..T, (modeForce l W (mode_freq i) t)^2) := by
    simp only [pow_zero,one_mul]
    exact hf
  obtain ⟨B,hB,hb,_⟩ := h.mode_cost mode_freq mode_freq_ge mode_freq_cos hs hst 0 hi hv
  exact ⟨B,hB,fun i t ht => hb i t ⟨hs'.trans ht.1,ht.2⟩⟩

theorem UnitFlow.mode_trace (h : UnitFlow R ω l W Q) (ha : 0 < a) (ht : a ≤ T) :
    ContinuousOn (fun t => ∑' i, modeCost mode_freq W 2 i t) (Icc a T) ∧
      ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ I : Finset ℕ, (∀ i ∈ I, n ≤ i) →
        ∀ t ∈ Icc a T, |∑ i ∈ I, modeCost mode_freq W 2 i t| ≤ ε := by
  obtain ⟨B,hB,hb⟩ := h.mode_majorant ha ht
  exact mode_uniform hB (h.cost_cont mode_freq 2) hb

def modeDistance (W : ℝ → Fin 5 → ℝ → ℝ) (s t : ℝ) :=
  ∑' i, (1+(mode_freq i)^2)^2 *
    (modeValue W (mode_freq i) t - modeValue W (mode_freq i) s)^2

theorem UnitFlow.mode_continuity (h : UnitFlow R ω l W Q) {s : ℝ} (hs : 0 < s) :
    Tendsto (modeDistance W s) (𝓝 s) (𝓝 0) := by
  have ha : 0 < s/2 := by positivity
  have ht : s/2 ≤ s+1 := by linarith
  have hu : s ∈ Ioo (s/2) (s+1) := ⟨by linarith,by linarith⟩
  obtain ⟨B,hB,hb⟩ := h.mode_majorant ha ht
  let E := fun (i : ℕ) (t : ℝ) => (1+(mode_freq i)^2)^2 *
    (modeValue W (mode_freq i) t - modeValue W (mode_freq i) s)^2
  have hc (i : ℕ) : Continuous (E i) := by
    have hi : Continuous (modeValue W (mode_freq i)) :=
      modePair_cont (f := fun t => W t 0) h.weak.c₀ (modeSin_cont _)
    exact continuous_const.mul ((hi.sub continuous_const).pow 2)
  have hh (i : ℕ) (t : ℝ) (ht : t ∈ Icc (s/2) (s+1)) : |E i t| ≤ 4*B i := by
    have he := (le_abs_self _).trans (hb i t ht)
    have hj := (le_abs_self _).trans (hb i s (Ioo_subset_Icc_self hu))
    have e (x y : ℝ) : (x-y)^2 ≤ 2*x^2+2*y^2 := by nlinarith [sq_nonneg (x+y)]
    unfold E
    rw [abs_of_nonneg (by positivity)]
    apply (mul_le_mul_of_nonneg_left (e _ _) (sq_nonneg _)).trans
    unfold modeCost at he hj
    linarith only [he,hj]
  have hd : ContinuousOn (modeDistance W s) (Icc (s/2) (s+1)) :=
    (mode_uniform (hB.mul_left 4) hc hh).1
  have he : modeDistance W s s = 0 := by simp [modeDistance]
  rw [← he]
  exact hd.continuousAt (Icc_mem_nhds hu.1 hu.2)

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.mode_trace
#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.mode_continuity
