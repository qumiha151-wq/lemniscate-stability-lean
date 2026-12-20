import SolitonClassification.Gap.StressProduct

/-! # A large stress product forces nonzero turn on every support lap. -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
open Branch
namespace Selected
open SlowStress
namespace Gap

open Exponential

def Carries (p : Circuit) := ∃ g : p.slow.Chart, ∀ l : ℝ, ∀ j : p.SupportLap l,
  Directed ⟨p,g,l,j⟩

theorem carries {p : ℕ → Circuit} (v : ∀ n, 0<floor (p n))
    (h : Tendsto (fun n => separation (p n)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, Carries (p n) := by
  have k := pitch_limit v h
  have u := h.const_mul (Circuit.universal*√2)
  have t := (h.mul_const ceiling).const_mul budget
  have m := ((k.const_mul 3000).mul_const (π/2)).add (h.const_mul (320000*budget*ceiling))
  rw [mul_zero] at u
  rw [zero_mul,mul_zero] at t
  rw [mul_zero,zero_mul,mul_zero,add_zero] at m
  filter_upwards [u.eventually_le_const zero_lt_one,
    t.eventually_le_const (by norm_num : (0:ℝ)<1/10000),
    k.eventually_le_const (by norm_num : (0:ℝ)<1/4),
    m.eventually_le_const (by norm_num : (0:ℝ)<1/128)] with n a b c d
  obtain ⟨g⟩ := chart_exists _ (v n) a
  refine ⟨g,fun l j => Calm.directed ⟨b,?_⟩ d⟩
  rw [div_le_iff₀ (v n)] at c
  change |(p n).b| ≤ 1/4
  linarith only [c,(floor_range (p n)).2]

theorem large_product : ∃ R : ℝ, 0<R ∧ ∀ p : Circuit, R<product p → Carries p := by
  by_contra! h
  choose p v m using fun n : ℕ => h (n+1) (by positivity)
  have i (n) : 0<product (p n) := lt_trans (by positivity) (v n)
  have k : Tendsto (fun n => product (p n)) atTop atTop :=
    tendsto_atTop_mono (fun n => show (n:ℝ)≤product (p n) by linarith [v n])
      tendsto_natCast_atTop_atTop
  obtain ⟨n,a⟩ := (carries (fun n => product_pos (i n)) (separation_limit i k)).exists
  exact m n a

theorem zero_turn_bound : ∃ R : ℝ, 0<R ∧ ∀ p : Circuit, ∀ l, p.SupportLap l →
    Physical.turn p l=0 → p.H^2*p.minimumStress^3≤R := by
  obtain ⟨R,i,h⟩ := large_product
  refine ⟨R,i,fun p l j e => ?_⟩
  by_contra! w
  obtain ⟨_,d⟩ := h p w
  exact (d l j).nonzero e

end Gap
end Selected

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Selected.Gap.large_product
#print axioms ClosedSimilarity.Limits.Selected.Gap.zero_turn_bound
