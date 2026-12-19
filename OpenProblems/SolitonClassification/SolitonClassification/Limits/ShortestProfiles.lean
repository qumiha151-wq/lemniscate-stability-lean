import SolitonClassification.Limits.UniformTrace

/-! # Rigidity of the entire sequence near the limiting length bound -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

def outward (t : ℝ) : ℂ × ℂ := ((γ*t:ℝ), (1-(omega0*t)^2:ℝ))
def inward (t : ℝ) : ℂ × ℂ := ((halfTime+D-t:ℝ),0)

theorem orient_cancel {z : ℂ} (h : ‖z‖=1) (u : ℂ) : u*z*conj z=u := by
  rw [mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,h,one_pow,Complex.ofReal_one,mul_one]

theorem align_limit {p : ℕ → Profile} {I : Set ℝ} {F : ℝ → ℂ × ℂ}
    (h : Tendsto (fun n => (p n).H) atTop atTop)
    (l : Tendsto (fun n => (p n).length) atTop (𝓝 minLength))
    (k : IsCompact I) (c : Continuous F)
    (read : ∀ Y W, Trace Y W → Straight Y W → recovery Y W → EqOn (orient Y W) F I) :
    TendstoUniformlyOn (fun n => (p n).aligned) F atTop I := by
  apply uniform_from_subsequences k c
  intro u hu
  obtain ⟨v,hv,Y,W,a⟩ := Profile.compact (p:=p ∘ u) (h.comp hu)
  obtain ⟨i,j⟩ := shortest_limit a (l.comp (hu.comp hv.tendsto_atTop))
  refine ⟨v,hv.tendsto_atTop,fun t ht => ?_⟩
  rw [←read Y W (Profile.trace a) i j ht]
  exact a.aligned t

theorem shortest_profiles (p : ℕ → Profile)
    (h : Tendsto (fun n => (p n).H) atTop atTop)
    (l : Tendsto (fun n => (p n).length) atTop (𝓝 minLength)) :
    TendstoUniformlyOn (fun n => (p n).aligned) outward atTop (Icc (-halfTime) halfTime) ∧
    TendstoUniformlyOn (fun n => (p n).aligned) inward atTop (Icc halfTime (halfTime+2*D)) := by
  constructor
  · apply align_limit h l isCompact_Icc (by unfold outward;fun_prop)
    intro Y W a i _ t ht
    obtain ⟨j,k⟩ := i.2.2.2 t ht
    rw [orient,j,k,orient_cancel a.peak,orient_cancel a.peak]
    rfl
  · apply align_limit h l isCompact_Icc (by unfold inward;fun_prop)
    intro Y W a _ j t ht
    obtain ⟨i,k⟩ := j t ht
    rw [orient,i,k,orient_cancel a.peak,zero_mul]
    rfl

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.shortest_profiles
