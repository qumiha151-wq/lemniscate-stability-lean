import SolitonClassification.MomentPitch

noncomputable section
open Set Filter MvPolynomial
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

/-- Polynomial overestimates, chosen so that the same constants serve
for the coordinate bounds and for the differentiated equations. -/
def width {A : Type*} [CommRing A] (M : A) :=
  1+M+2*amplitude M+4*allowance M
def slopeCap {A : Type*} [CommRing A] (T : A) := T + T*T
def jetCap {A : Type*} [CommRing A] (T : A) :=
  T+slopeCap T+slopeCap T*T+2*T^3
def ceiling {A : Type*} [CommRing A] (M : A) := jetCap (width M)*(width M)^2

theorem width_bounds {M : ℝ} (p : 0<M) :
    1≤width M ∧ M≤width M ∧ 2*amplitude M≤width M ∧ 4*allowance M≤width M := by
  have a : 0<amplitude M := by unfold amplitude; positivity
  have b : 0<swing M := by unfold swing; positivity
  have c : 0<allowance M := by unfold allowance; positivity
  unfold width
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [p,a,c]

theorem jet_big {T : ℝ} (p : 1≤T) :
    T≤jetCap T ∧ slopeCap T≤jetCap T ∧ T^3+slopeCap T*T+T^3≤jetCap T ∧
      slopeCap T+2*T^3≤jetCap T := by
  have t := zero_lt_one.trans_le p
  have d : 0<slopeCap T := by unfold slopeCap; positivity
  unfold jetCap
  refine ⟨?_,?_,?_,?_⟩ <;>
    linarith only [t,d,mul_pos d t,pow_pos t 3]

namespace Marked
variable {m : Marked} {T M : ℝ}

structure Small (m : Marked) (T : ℝ) : Prop where
  anchor : m.Anchored
  one : 1≤T
  period : m.curve.period≤T
  recip : m.curve.period⁻¹≤T
  rot : |m.rot|≤T
  along : ∀ t, |m.along t|≤T
  k : ∀ t, |m.curve.k t|≤T
  v : ∀ t, |m.curve.v t|≤T

theorem size_of_length (h : m.Anchored) (c : m.Reduced) (hl : m.curve.period≤M) :
    m.Small (width M) := by
  obtain ⟨a,b,d,f⟩ := width_bounds (m.curve.period_pos.trans_le hl)
  obtain ⟨g,t⟩ := stress_bound h hl
  have y := angular_bound h c hl 0
  refine ⟨h,a,hl.trans b,(reciprocal h hl).trans d,?_,
    fun r => (angular_bound h c hl r).1.trans f,
    fun r => (t r).2.2.trans d,fun r => (t r).1.trans ?_⟩
  · linarith only [y.2,f,abs_nonneg m.rot]
  · linarith only [d,g]

theorem Small.across_rate_bound (h : m.Small T) (t : ℝ) :
    |m.rot-m.curve.k t*m.along t| ≤ slopeCap T := by
  have r := zero_le_one.trans h.one
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact add_le_add h.rot (mul_le_mul (h.k t) (h.along t) (abs_nonneg _) r)

theorem Small.cubic (h : m.Small T) (t : ℝ) : |m.curve.k t^3/2|≤T^3 := by
  rw [abs_div,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have v := pow_le_pow_left₀ (abs_nonneg _) (h.k t) 3
  linarith only [v,pow_nonneg (abs_nonneg (m.curve.k t)) 3]

theorem Small.across (h : m.Small T) (t : ℝ) :
    |m.across t|≤T^3+slopeCap T*T := by
  have u := zero_lt_one.trans_le h.one
  have d : 0≤slopeCap T := by unfold slopeCap; positivity
  obtain ⟨s,w⟩ := cycle_zero m.curve.period_pos m.curve.periodic_v m.v_rate
  have q : |m.across s|≤T^3 := by
    rw [show m.across s= -(m.curve.k s^3/2) by linarith,abs_neg]
    exact h.cubic s
  have k := cycle_spread m.curve.period_pos m.across_period m.across_rate d
    h.across_rate_bound t s
  calc
    _ = |m.across s+(m.across t-m.across s)| := by rw [add_sub_cancel]
    _ ≤ _ := (abs_add_le _ _).trans
      (add_le_add q (k.trans (mul_le_mul_of_nonneg_left h.period d)))

end Marked

end ClosedSimilarity.ShapeMoments
#print axioms ClosedSimilarity.ShapeMoments.width_bounds
#print axioms ClosedSimilarity.ShapeMoments.Marked.size_of_length
#print axioms ClosedSimilarity.ShapeMoments.Marked.Small.across
