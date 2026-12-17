import Migration.Drift.Resonance

/-! The unique optimal zero-mean shift and its robustness. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Drift
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open MeasureTheory Real
open scoped Interval

variable {L : ℝ} {f g : ℝ → ℝ}

theorem avg_strict (hL : 0 < L) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Icc (0:ℝ) L, f x ≤ g x)
    (hne : ∃ x ∈ Icc (0:ℝ) L, f x < g x) :
    avg L f < avg L g :=
  mul_lt_mul_of_pos_left
    (intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hL
      hf.continuousOn hg.continuousOn (fun x hx => h x ⟨hx.1.le,hx.2⟩) hne)
    (inv_pos.mpr hL)

theorem avg_positive (hL : 0 < L) (hf : Continuous f)
    (h : ∀ x ∈ Icc (0:ℝ) L, 0 ≤ f x)
    (hne : ∃ x ∈ Icc (0:ℝ) L, 0 < f x) :
    0 < avg L f := by
  simpa only [avg_const hL] using avg_strict hL (f := fun _ => 0)
    continuous_const hf h hne

/-- The unique zero-mean shift attaining the optimal uniform lower bound. -/
def level (L : ℝ) (f : ℝ → ℝ) (x : ℝ) := avg L f - f x

theorem zero_budget (hL : 0 < L) (hf : Continuous f) : avg L (level L f) = 0 := by
  have e := avg_add L hf ((continuous_const (y := avg L f)).sub hf)
  have a : (fun x => f x + (avg L f - f x)) = fun _ => avg L f := by funext x; ring
  change avg L (fun x => f x + (avg L f - f x)) = avg L f + avg L (level L f) at e
  rw [a,avg_const hL] at e
  linarith

theorem unique_level (hL : 0 < L) (hf : Continuous f) (hg : Continuous g) (budget : avg L g = 0)
    (h : ∀ x ∈ Icc (0:ℝ) L, avg L f ≤ f x + g x) :
    EqOn g (level L f) (Icc 0 L) := by
  intro x hx
  change g x = avg L f - f x
  apply le_antisymm _ (by linarith only [h x hx])
  by_contra! bad
  have t := avg_strict hL (f := fun _ => avg L f) continuous_const
    (g := fun y => f y + g y) (hf.add hg) h ⟨x,hx,by linarith only [bad]⟩
  rw [avg_const hL,avg_add L hf hg,budget,add_zero] at t
  exact lt_irrefl _ t

theorem optimal_level (hL : 0 < L) (hf : Continuous f) (c : ℝ) :
    (∃ g : ℝ → ℝ, Continuous g ∧ avg L g = 0 ∧
      ∀ x ∈ Icc (0:ℝ) L, c ≤ f x + g x) ↔ c ≤ avg L f := by
  constructor
  · rintro ⟨g,hg,budget,h⟩
    by_contra! bad
    have a := unique_level hL hf hg budget fun x hx => bad.le.trans (h x hx)
    have e := a (show (0:ℝ) ∈ Icc 0 L from ⟨le_rfl,hL.le⟩)
    unfold level at e
    linarith only [e,bad,h 0 ⟨le_rfl,hL.le⟩]
  · intro hc
    refine ⟨level L f, continuous_const.sub hf,zero_budget hL hf, fun x _ => ?_⟩
    unfold level
    linarith only [hc]

end

section

open MeasureTheory Real
open scoped Interval

namespace Cell

variable (p : Cell) {L : ℝ} {w : ℝ → ℝ}

/-- Put the early change at each point, move some of it, then let the wave relax. -/
def corrected (w g : ℝ → ℝ) (x : ℝ) :=
  p.P₃ * w x + g x + p.Q₃ * w x

def halfShift (L : ℝ) (w : ℝ → ℝ) (x : ℝ) :=
  p.P₃ / 2 * (avg L w - w x)

theorem share (L : ℝ) (w : ℝ → ℝ) :
    p.halfShift L w = level L (fun x => -p.Q₃ * w x) := by
  funext x
  rw [level, avg_smul, halfShift, p.factor_two]
  ring

theorem distribute (L : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    p.corrected w (p.halfShift L w) x = -p.Q₃ * avg L w := by
  rw [corrected,halfShift,p.factor_two]
  ring

theorem budget (hL : 0 < L) (hw : Continuous w) :
    avg L (p.halfShift L w) = 0 := by
  rw [p.share]
  exact zero_budget hL (continuous_const.mul hw)

theorem best (hL : 0 < L) (hw : Continuous w) (c : ℝ) :
    (∃ g : ℝ → ℝ, Continuous g ∧ avg L g = 0 ∧
      ∀ x ∈ Icc (0:ℝ) L, c ≤ p.corrected w g x) ↔ c ≤ -p.Q₃ * avg L w := by
  have e (g : ℝ → ℝ) (x : ℝ) : p.corrected w g x = -p.Q₃ * w x + g x := by
    rw [corrected,p.factor_two]; ring
  simp_rw [e]
  rw [optimal_level hL (f := fun x => -p.Q₃ * w x) (continuous_const.mul hw) c,avg_smul]

theorem unique (hL : 0 < L) (hw : Continuous w) {g : ℝ → ℝ} (hg : Continuous g)
    (budget : avg L g = 0)
    (h : ∀ x ∈ Icc (0:ℝ) L, -p.Q₃ * avg L w ≤ p.corrected w g x) :
    EqOn g (p.halfShift L w) (Icc 0 L) := by
  rw [p.share]
  apply unique_level (f := fun x => -p.Q₃ * w x) hL (continuous_const.mul hw) hg budget
  intro x hx
  rw [avg_smul]
  have e := h x hx
  rw [corrected,p.factor_two] at e
  linarith only [e]

/-- Only a single point of strict positivity of the continuous envelope is needed.
An arbitrary observation label may be a cap point or a sheet point. The latter
need not use a globally injective coordinate. The scale is typically λ³. -/
theorem one_patch {α : Type*} {ε scale : ℕ → ℝ} {height : ℕ → α → ℝ}
    (hL : 0 < L) (hw : Continuous w)
    (hn : ∀ x ∈ Icc (0:ℝ) L, 0 ≤ w x)
    (hp : ∃ x ∈ Icc (0:ℝ) L, 0 < w x) (hq : p.Q₃ < 0)
    (lim : Tendsto ε atTop (𝓝 0))
    (hs : ∀ᶠ n in atTop, 0 < scale n)
    (obs : ∀ᶠ n in atTop, ∀ a,
      scale n * (-p.Q₃ * avg L w) ≤ height n a ∨
      ∃ x, scale n * (p.corrected w (p.halfShift L w) x - ε n) ≤ height n a) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ a, 0 < scale n * c ∧ scale n * c ≤ height n a := by
  have hi := mul_pos (neg_pos.mpr hq) (avg_positive hL hw hn hp)
  refine ⟨_,half_pos hi,?_⟩
  filter_upwards [lim.eventually (gt_mem_nhds (half_pos hi)),hs,obs] with n he hs' ob
  intro a
  refine ⟨mul_pos hs' (half_pos hi),?_⟩
  rcases ob a with cap | ⟨x,sheet⟩
  · exact (mul_le_mul_of_nonneg_left (half_le_self hi.le) hs'.le).trans cap
  · rw [p.distribute] at sheet
    exact (mul_le_mul_of_nonneg_left (by linarith only [he]) hs'.le).trans sheet

end Cell

end

end MigrationGeometry.Drift
