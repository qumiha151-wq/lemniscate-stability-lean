import LengthGrowth.ActualFlow.ModeRapid
import LengthGrowth.ActualFlow.ModeBlock
import LengthGrowth.ActualFlow.ModeRoot

/-! A spatial gain under a bound on the projected forcing.
No derivative of the length or the forcing in time is used. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {u v : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {T R ω : ℝ} {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
variable {l : ℝ → ℝ}

def modeBandBound (l : ℝ → ℝ) (W : ℝ → Fin 5 → ℝ → ℝ) (s T : ℝ) (r : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂volume.restrict (Ioc s T), ∀ N : ℝ, 1 ≤ N →
    ∀ I : Finset ℕ, (∀ i ∈ I, N ≤ mode_freq i ∧ mode_freq i ≤ 2*N) →
      bandEnergy I mode_freq (fun i => modeForce l W (mode_freq i)) 0 t ≤ C*N^4/(N^r)^2

theorem UnitFlow.mode_improve (h : UnitFlow R ω l W Q)
    {s a : ℝ} (hs : 0 < s) (ha : s < a) (ht : a ≤ T) (r : ℕ)
    (hf : modeBandBound l W s T r) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ N : ℝ in atTop, ∀ I : Finset ℕ, (I.card : ℝ) ≤ N →
      (∀ i ∈ I, N ≤ mode_freq i ∧ mode_freq i ≤ 2*N) →
      ∀ t ∈ Icc a T, (∑ i ∈ I, |mode_freq i ^ (r+1) * modeValue W (mode_freq i) t|) ≤
        2^(r+1)*D/Real.sqrt N := by
  obtain ⟨C,hC,hb⟩ := hf
  have hsT := ha.le.trans ht
  obtain ⟨α,hα,hq⟩ := h.mode_coercive (hs.trans_le hsT)
  let M := (endNorm 1 (W s 0))^2/2
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨Real.sqrt (1+C/α^2),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),mode_rapid hα (sub_pos.mpr ha) hM r]
    with N hn hd I hi hx t hta
  have hp := zero_lt_one.trans_le hn
  have hc : ∀ᵐ t ∂volume.restrict (Ioc s T), α ≤ (l t)⁻¹ ^ 4 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using
      hq t ⟨(hs.trans ht.1).le,ht.2⟩
  have hr := mode_block I mode_freq (fun i => modeValue W (mode_freq i))
    (fun i => modeForce l W (mode_freq i)) hsT hα hp (fun i h => (hx i h).1) hc
    (fun i _ => (h.mode_ode (mode_freq_cos i) hs hsT).1)
    (fun i _ => (h.mode_ode (mode_freq_cos i) hs hsT).2)
    (by positivity : 0 ≤ C*N^4/(N^r)^2) (hb.mono (fun _ e => e N hn I hx)) t
    ⟨ha.le.trans hta.1,hta.2⟩
  have hu : (∑ i ∈ I, (modeValue W (mode_freq i) s)^2) ≤ M :=
    mode_bessel_sin I mode_freq (fun i _ => zero_lt_one.trans_le (mode_freq_ge i))
      (fun i _ => mode_freq_cos i) mode_freq_injective.injOn (h.value_mem s)
  simp only [bandEnergy,pow_zero,one_mul] at hr
  exact mode_root I mode_freq (fun i => modeValue W (mode_freq i) t) r hn (Real.sqrt_nonneg (1+C/α^2))
    hi hx (mode_gain hn hα hC r (hd (t-s) (by linarith [hta.1]))
      (hr.trans (add_le_add (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le) le_rfl)))

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.mode_improve
