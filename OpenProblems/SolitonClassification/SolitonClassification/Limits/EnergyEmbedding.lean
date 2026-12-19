import SolitonClassification.Limits.EmbeddedThreshold

/-! # An independent bending-energy test for embeddedness -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

theorem period_bounded_energy {p : ℕ → Profile} {δ b : ℝ} (d : 0<δ)
    (h : Tendsto (fun n => (p n).H) atTop atTop)
    (m : ∀ n x, δ≤(p n).slow.w x) (u : ∀ n, (p n).energy≤b) :
    ∃ K, ∀ᶠ n in atTop, (p n).length≤K := by
  obtain ⟨C,c,g⟩ := arc_estimates
  have j := γ_pos
  have v : Tendsto (fun n => C*mesh (p n).H^2) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mesh,neg_div,mul_zero,zero_pow
      (by decide : (2:ℕ)≠0)] using
      (((tendsto_rpow_neg_atTop (show 0<(1:ℝ)/3 by norm_num)).comp h).pow 2).const_mul C
  refine ⟨(b+C)/(γ*δ/2),?_⟩
  filter_upwards [h.eventually (eventually_ge_atTop 1),
    v.eventually_lt_const (by positivity : 0<γ*δ/2)] with n e k
  have i := (abs_le.mp (g _ e 0 (0+(p n).length)
    (le_add_of_nonneg_right (p n).length_pos.le)).bending).1
  rw [(p n).arc_period_energy,Profile.arcStress,zero_add,sub_zero] at i
  have a := intervalIntegral.integral_mono_on (μ:=volume) (p n).length_pos.le
    (intervalIntegrable_const (c:=δ)) ((p n).slow.w_c.intervalIntegrable _ _)
    (fun x _ => m n x)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at a
  rw [le_div_iff₀ (by positivity : 0<γ*δ/2)]
  linarith [mul_le_mul_of_nonneg_left ((div_le_one (p n).Hp).mpr e) c.le,
    mul_le_mul_of_nonneg_right k.le (p n).length_pos.le,
    mul_le_mul_of_nonneg_left a j.le,u n]

theorem embedded_by_energy {δ B : ℝ} (d : 0<δ) (k : B<4*minEnergy) :
    ∃ R : ℝ, ∀ p : Profile, R≤p.H → (∀ x, δ≤p.slow.w x) → p.energy≤B → p.Simple := by
  apply by_large_sequence
  intro p h b
  push Not at b
  have v := fun n => (b n).1
  obtain ⟨φ,Y,W,L,_,a,l,e,_⟩ := elliptic_subsequence d h v
    (period_bounded_energy d h v (fun n => (b n).2.1))
  obtain ⟨q,m⟩ := (Profile.closed_trace a l).ellipse_moments e
  have u := obstructed_turns a l e m (fun n => (b (φ n)).2.2)
  have i : mass W L≤B := le_of_tendsto (Profile.energy_limit a l)
    (Eventually.of_forall fun n => (b (φ n)).2.1)
  linarith [mul_le_mul_of_nonneg_right u minEnergy_pos.le,(m.bounds e).2.1]

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.embedded_by_energy
