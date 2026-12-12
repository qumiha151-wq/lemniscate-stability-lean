import SolitonClassification.DiameterReturn

noncomputable section
open Filter Topology

namespace ClosedSimilarity.SlowStress.Inner
variable {E : Type*} [NormedAddCommGroup E]

/-- After removal of the alternating phase, z is either first Fourier
coefficient. a bounds the first pair and b bounds all the higher modes.
These hypotheses are the estimates from the two-step cancellation. -/
structure Bounds (a b : ℕ → ℝ) (z : ℕ → E) : Prop where
  posA : ∀ n ≥ 61, 0 ≤ a n
  posB : ∀ n ≥ 61, 0 ≤ b n
  startA : a 61 ≤ 23/100
  startB : b 61 ≤ 3/5
  startZ : 3/20 ≤ ‖z 61‖
  firstA : a 62 ≤ 24/100
  firstZ : dist (z 62) (z 61) ≤ 1/100
  high : ∀ n ≥ 61, b (n+1) ≤ 52/100*b n + a n/n
  pair : ∀ n ≥ 61, a (n+2) ≤ a n + 2*a n/(n:ℝ)^2 + 2*b n/n
  change : ∀ n ≥ 61, dist (z (n+2)) (z n) ≤ 2*a n/(n:ℝ)^2 + 2*b n/n
  next : ∀ n ≥ 61, dist (z (n+1)) (z n) ≤ (a n+b n)/n

def reserve (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  42/10 * b n/n + 217/100 / ((n:ℝ)-1)

variable {a b : ℕ → ℝ} {z : ℕ → E}

theorem reserve_pos {n : ℕ} (hn : 61 ≤ n) (h : 0 ≤ b n) : 0 ≤ reserve b n := by
  have t : (61:ℝ) ≤ n := by exact_mod_cast hn
  have t' : 0 < (n:ℝ)-1 := by linarith
  unfold reserve
  positivity

private theorem decrease {x u v r : ℝ} (hx : 61 ≤ x) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hr : r ≤ 35/100) (h : v ≤ 52/100*u + r/x) :
    42/10*v/(x+1) + 217/100/x + (2*r/x^2+2*u/x) ≤
    42/10*u/x + 217/100/(x-1) := by
  have px : 0 < x := by linarith
  have py : 0 < x-1 := by linarith
  have h₁ : 42/10*v/(x+1) ≤ 42/10*(52/100*u + r/x)/x := by
    apply (div_le_div_of_nonneg_left (by positivity) px (show x ≤ x+1 by linarith)).trans
    gcongr
  have h₂ : 217/100/x + 217/100/x^2 ≤ 217/100/(x-1) := by
    field_simp
    linarith
  have h₃ : 42/10*(52/100*u + r/x)/x + (2*r/x^2+2*u/x) ≤ 42/10*u/x + 217/100/x^2 := by
    field_simp
    nlinarith only [hr,mul_nonneg hu px.le]
  linarith only [h₁,h₂,h₃]

namespace Bounds
variable (h : Bounds a b z)
include h

theorem drop {n : ℕ} (hn : 61 ≤ n) (ha : a n ≤ 35/100) :
    reserve b (n+1) + (2*a n/(n:ℝ)^2+2*b n/n) ≤ reserve b n := by
  unfold reserve
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  exact decrease (by exact_mod_cast hn) (h.posB n hn) (h.posB _ (by omega)) ha (h.high n hn)

theorem control {n : ℕ} (hn : 61 ≤ n) :
    a n + reserve b n ≤ 35/100 ∧ a (n+1) + reserve b n ≤ 35/100 ∧ b n ≤ 1 ∧
    61/1000 + reserve b n ≤ ‖z n‖ ∧ 61/1000 + reserve b n ≤ ‖z (n+1)‖ := by
  induction n, hn using Nat.le_induction with
  | base =>
    have q : reserve b 61 ≤ 78/1000 := by
      norm_num [reserve]
      linarith [h.startB]
    have f := norm_sub_norm_le (z 61) (z 62)
    rw [← dist_eq_norm,dist_comm] at f
    norm_num
    refine ⟨?_,?_,?_,?_,?_⟩ <;>
      linarith only [q,h.startA,h.firstA,h.startB,h.startZ,h.firstZ,f]
  | succ n hn ih =>
    obtain ⟨ha,ha',hb,hz,hz'⟩ := ih
    have A : a n ≤ 35/100 := by linarith [reserve_pos hn (h.posB n hn)]
    have d := h.drop hn A
    have t : (61:ℝ) ≤ n := by exact_mod_cast hn
    have a0 := h.posA n hn
    have b0 := h.posB n hn
    have dec : reserve b (n+1) ≤ reserve b n :=
      (le_add_of_nonneg_right (by positivity)).trans d
    have r : a n/n ≤ 1/100 := (div_le_iff₀ (by linarith : 0 < (n:ℝ))).mpr (by linarith)
    have f := norm_sub_norm_le (z n) (z (n+2))
    rw [← dist_eq_norm,dist_comm] at f
    exact ⟨by linarith only [ha',dec], by linarith only [ha,d,h.pair n hn],
      by linarith only [hb,r,h.high n hn], by linarith only [hz',dec],
      by linarith only [hz,d,f,h.change n hn]⟩

end Bounds
end ClosedSimilarity.SlowStress.Inner
#print axioms ClosedSimilarity.SlowStress.Inner.Bounds.control
