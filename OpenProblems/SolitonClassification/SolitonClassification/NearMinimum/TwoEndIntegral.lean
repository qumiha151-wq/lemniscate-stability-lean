import SolitonClassification.NearMinimum.CoupledModes

/-! # A two-ended dominated convergence lemma for expanding radial windows -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Excess Spiral
namespace Passage

namespace Integral
variable {r : ℕ → ℝ} {f g : ℕ → ℝ → ℝ} {C t x L M : ℝ}
variable {u v h k : ℝ → ℝ}

/-- A sequence of primitives with an integrable two-sided envelope. -/
structure Controlled (r : ℕ → ℝ) (f g : ℕ → ℝ → ℝ) (C : ℝ) : Prop where
  long : Tendsto r atTop atTop
  nn : 0≤C
  regular : ∀ᶠ n in atTop, ContinuousOn (g n) (Icc 0 (r n)) ∧
    ∀ t∈Icc 0 (r n), HasDerivAt (f n) (g n t) t ∧ |g n t|≤C*envelope (r n) t

def Matches (g : ℕ → ℝ → ℝ) (u h : ℝ → ℝ) :=
  ContinuousOn h (Ici 0) ∧ ∀ t≥0, HasDerivAt u (h t) t ∧ Tendsto (fun n => g n t) atTop (𝓝 (h t))

def backward (r : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) := -f n (r n-t)
def reflect (r : ℕ → ℝ) (g : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) := g n (r n-t)

namespace Controlled
variable (p : Controlled r f g C)
include p

theorem reverse : Controlled r (backward r f) (reflect r g) C := by
  refine ⟨p.long,p.nn,?_⟩
  filter_upwards [p.regular] with n e
  have m {t} (i : t∈Icc 0 (r n)) : r n-t∈Icc 0 (r n) :=
    ⟨sub_nonneg.mpr i.2,sub_le_self _ i.1⟩
  refine ⟨e.1.comp (continuous_const.sub continuous_id).continuousOn (fun _ i => m i),?_⟩
  intro t i
  obtain ⟨a,b⟩ := e.2 _ (m i)
  refine ⟨(a.comp t ((hasDerivAt_id' t).const_sub _)).neg.congr_deriv (by
    simp [reflect]),?_⟩
  simpa only [reflect,envelope,sub_sub_cancel,add_comm] using b

theorem local_limit (h : Matches g u v) (j : 0≤t) :
    Tendsto (fun n => f n t-f n 0) atTop (𝓝 (u t-u 0)) := by
  have y : ∀ᶠ n in atTop, ContinuousOn (g n) (uIcc 0 t) ∧
      ∀ s∈uIcc 0 t, HasDerivAt (f n) (g n s) s ∧ ‖g n s‖≤C*2 := by
    rw [uIcc_of_le j]
    filter_upwards [p.regular,p.long.eventually (eventually_ge_atTop t)] with n b i
    have d : Icc 0 t ⊆ Icc 0 (r n) := Icc_subset_Icc le_rfl i
    refine ⟨b.1.mono d,?_⟩
    intro s k
    obtain ⟨l,a⟩ := b.2 s (d k)
    exact ⟨l,by rw [Real.norm_eq_abs];exact a.trans (mul_le_mul_of_nonneg_left (envelope_le (d k)) p.nn)⟩
  have z (s : ℝ) (i : s∈uIcc 0 t) : 0≤s := by rw [uIcc_of_le j] at i;exact i.1
  have w := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F:=g) (f:=v) (a:=0) (b:=t) (μ:=volume) (fun _ => C*2)
    (y.mono fun _ a => (a.1.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (y.mono fun _ a => Eventually.of_forall fun _ b => (a.2 _ (uIoc_subset_uIcc b)).2)
    intervalIntegrable_const
    (Eventually.of_forall fun _ b => (h.2 _ (z _ (uIoc_subset_uIcc b))).2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s i => (h.2 s (z s i)).1)
    (h.1.mono fun _ i => z _ i).intervalIntegrable] at w
  exact w.congr' (y.mono fun _ a => intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ i => (a.2 _ i).1) a.1.intervalIntegrable)

end Controlled
end Integral
end Passage

end

/-! ## The integral reduces to the two endpoint limits -/

section
open Excess Spiral
namespace Passage

namespace Integral
variable {r : ℕ → ℝ} {f g : ℕ → ℝ → ℝ} {C t x L M : ℝ}
variable {u v h k : ℝ → ℝ}

namespace Controlled
variable (p : Controlled r f g C)
include p

theorem middle (j : 0≤t) :
    ∀ᶠ n in atTop, |f n (r n-t)-f n t|≤4000*C*χ t := by
  filter_upwards [p.regular,p.long.eventually (eventually_ge_atTop (2*t))] with n m l
  have y : t≤r n-t := by linarith only [l]
  have k := variation (z:=f n) j (sub_le_self (r n) j) y p.nn (by
    intro x i
    exact ⟨_,m.2 x ⟨j.trans i.1,i.2.trans (sub_le_self _ j)⟩⟩)
  rw [sub_sub_cancel] at k
  linarith only [k]

/-- The middle error goes to zero after the two compact windows grow. -/
theorem ends (a : Matches g u h) (b : Matches (reflect r g) v k)
    (l : Tendsto (fun x => u x-u 0) atTop (𝓝 L))
    (m : Tendsto (fun x => v x-v 0) atTop (𝓝 M)) :
    Tendsto (fun n => f n (r n)-f n 0) atTop (𝓝 (L+M)) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  have i : 0<ε/3 := by positivity
  have y := χ_limit.const_mul (4000*C)
  rw [mul_zero] at y
  obtain ⟨t,j,h,s⟩ := ((eventually_ge_atTop 0).and ((y.eventually_lt_const i).and
    (Metric.tendsto_nhds.mp (l.add m) _ i))).exists
  have w := (p.local_limit a j).add (p.reverse.local_limit b j)
  filter_upwards [p.middle j,Metric.tendsto_nhds.mp w _ i] with n r q
  simp only [Real.dist_eq,backward,sub_zero,abs_lt] at s q ⊢
  constructor <;> linarith only [s,q,abs_le.mp r,h]

end Controlled
end Integral
end Passage

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Integral.Controlled.local_limit
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Integral.Controlled.reverse
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Integral.Controlled.ends
