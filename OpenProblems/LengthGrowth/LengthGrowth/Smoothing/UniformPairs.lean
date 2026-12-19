import LengthGrowth.Smoothing.Upgrade

/-! # Uniform convergence relative to a moving reference -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace LengthGrowth.Smoothing


abbrev PlaneField := ℝ → ℝ → ℂ

def Close (F G : PlaneField) : Prop :=
  TendstoUniformlyOn (F-G) (fun _ => 0) atTop (Icc (0:ℝ) 1)

structure Match (F G : PlaneField) : Prop where
  close : Close F G
  sizes : ∃ M : ℝ,0<M ∧ ∀ᶠ t in atTop,∀ x∈Icc (0:ℝ) 1,‖F t x‖≤M ∧ ‖G t x‖≤M

namespace Match
variable {F G U V : PlaneField}

theorem small (a : Match F G) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ t in atTop,∀ x∈Icc (0:ℝ) 1,‖F t x-G t x‖<ε := by
  have k := Metric.tendstoUniformlyOn_iff.mp a.close ε ep
  simpa only [dist_zero_left,Pi.sub_apply] using k

theorem add (a : Match F G) (b : Match U V) : Match (F+U) (G+V) := by
  constructor
  · unfold Close
    rw [add_sub_add_comm]
    have h := a.close.add b.close
    rw [show ((fun _ : ℝ => (0:ℂ))+(fun _ : ℝ => (0:ℂ)))=(fun _ : ℝ => (0:ℂ)) from
      funext (fun _ => zero_add _)] at h
    exact h
  obtain ⟨M,m,hm⟩ := a.sizes
  obtain ⟨N,n,hn⟩ := b.sizes
  refine ⟨M+N,by positivity,?_⟩
  filter_upwards [hm,hn] with t ht kt
  intro x hx
  exact ⟨(norm_add_le ..).trans (add_le_add (ht x hx).1 (kt x hx).1),
    (norm_add_le ..).trans (add_le_add (ht x hx).2 (kt x hx).2)⟩

theorem mul (a : Match F G) (b : Match U V) : Match (F*U) (G*V) := by
  obtain ⟨M,m,hm⟩ := a.sizes
  obtain ⟨N,n,hn⟩ := b.sizes
  constructor
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε ep
    filter_upwards [hm,hn,a.small (by positivity : 0<ε/(2*N)),
      b.small (by positivity : 0<ε/(2*M))] with t ht kt p q
    intro x hx
    simp only [dist_zero_left,Pi.sub_apply,Pi.mul_apply]
    have i := (lt_div_iff₀ (by positivity : (0:ℝ)<2*N)).mp (p x hx)
    have j := (lt_div_iff₀ (by positivity : (0:ℝ)<2*M)).mp (q x hx)
    rw [show F t x*U t x-G t x*V t x=(F t x-G t x)*U t x+G t x*(U t x-V t x) by ring]
    apply (norm_add_le ..).trans_lt
    rw [norm_mul,norm_mul]
    linarith only [i,j,mul_le_mul_of_nonneg_left (kt x hx).1 (norm_nonneg (F t x-G t x)),
      mul_le_mul_of_nonneg_right (ht x hx).2 (norm_nonneg (U t x-V t x))]
  refine ⟨M*N,by positivity,?_⟩
  filter_upwards [hm,hn] with t ht kt
  intro x hx
  simp only [Pi.mul_apply,norm_mul]
  exact ⟨mul_le_mul (ht x hx).1 (kt x hx).1 (norm_nonneg _) m.le,
    mul_le_mul (ht x hx).2 (kt x hx).2 (norm_nonneg _) m.le⟩

theorem same (z : ℂ) : Match (fun _ _ => z) (fun _ _ => z) := by
  constructor
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε ep
    exact Eventually.of_forall (fun _ _ _ => by simpa using ep)
  exact ⟨‖z‖+1,by positivity,Eventually.of_forall
    (fun _ _ _ => ⟨le_add_of_nonneg_right zero_le_one,le_add_of_nonneg_right zero_le_one⟩)⟩

end Match

end LengthGrowth.Smoothing

#print axioms LengthGrowth.Smoothing.Match.mul
