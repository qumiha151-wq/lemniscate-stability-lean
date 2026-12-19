import SolitonClassification.Limits.VariationFrequency

/-! # Quantization of every limiting multi-cycle period near a circular state -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Phased

theorem LinearPeriod.half_turns {q L : ℝ} {D : ℝ → State} (a : LinearPeriod (circle q) L D)
    (h : q^2=3*γ) : ∃ n : ℕ, 1≤n ∧ omega0*L=n*π := by
  obtain ⟨t,m⟩ := a.active h
  obtain ⟨n,i,j⟩ := harmonic_period (x:=fun t => X (D t))
    (y:=fun t => γ*W (D t)-2*q*Y (D t)/3)
    (mul_pos two_pos omega0_pos) a.pos (fun s => left_d (a.matrix_d h s))
    (a.oscillator h) (a.periodic.comp X)
    (a.periodic.comp (fun z => γ*W z-2*q*Y z/3)) m
  exact ⟨n,i,by linarith⟩

theorem multiple_period {r : ℕ → ℝ} {f : ℕ → ℝ → State} {k : ℕ → ℕ} {L q : ℝ}
    (h : Tendsto r atTop atTop) (j : q^2=3*γ) (v : Near f (circle q))
    (a : ∀ n, Multiple (r n) (f n) (k n))
    (l : Tendsto (fun n => span (r n) (k n)) atTop (𝓝 L)) :
    0<L ∧ ∃ n : ℕ, 1≤n ∧ omega0*L=n*π := by
  obtain ⟨D,b⟩ := multiple_limit h (by exact zero_lt_one : 0<W (circle q)) v a l
  exact ⟨b.pos,b.half_turns j⟩

theorem short_is_single {r : ℕ → ℝ} {f : ℕ → ℝ → State} {k : ℕ → ℕ} {L q : ℝ}
    (h : Tendsto r atTop atTop) (j : q^2=3*γ) (v : Near f (circle q))
    (a : ∀ n, Trajectory (r n) (f n)) (b : ∀ n, 1≤k n)
    (u : ∀ n, Function.Periodic (f n) (span (r n) (k n)))
    (l : Tendsto (fun n => span (r n) (k n)) atTop (𝓝 L))
    (i : omega0*L<π) :
    ∀ᶠ n in atTop, Function.Periodic (f n) (tick (r n)) := by
  by_contra c
  obtain ⟨φ,s,d⟩ := extraction_of_frequently_atTop (not_eventually.mp c)
  obtain ⟨_,m,w,e⟩ := multiple_period (k:=k ∘ φ) (h.comp s.tendsto_atTop) j
    (v.comp s) (fun n => ⟨a _,b _,u _,d n⟩) (l.comp s.tendsto_atTop)
  rw [e] at i
  exact i.not_ge (le_mul_of_one_le_left pi_pos.le (by exact_mod_cast w))

end Phased

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Phased.multiple_period
#print axioms ClosedSimilarity.Limits.Phased.short_is_single
