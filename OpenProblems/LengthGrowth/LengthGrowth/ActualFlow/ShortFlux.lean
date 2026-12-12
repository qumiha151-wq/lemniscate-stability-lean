import LengthGrowth.ActualFlow.RotatingCertificate
import LengthGrowth.ActualFlow.RotatingBalance

noncomputable section
open Filter Topology
namespace LengthGrowth.RotatingFront.Matching
open Tail

namespace Front
variable {a : Profile} (h : Front a)
include h

theorem limits : Tendsto a.k atTop (𝓝 1) ∧ Tendsto a.p atTop (𝓝 0) ∧
    Tendsto a.F atTop (𝓝 (1/2)) ∧ Tendsto a.G atTop (𝓝 (-a.w)) := by
  have shift : Tendsto (fun s : ℝ => s-112) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-112:ℝ) tendsto_id
  have arg : Tendsto (fun s : ℝ => -(s-112)/8) atTop atBot := by
    simp only [neg_div]
    exact tendsto_neg_atTop_atBot.comp (shift.atTop_div_const (by norm_num))
  have lim : Tendsto (fun s : ℝ => 2/10^10 * Real.exp (-(s-112)/8)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      (Real.tendsto_exp_atBot.comp arg).const_mul (2/10^10:ℝ)
  have each (f : ℝ → ℝ) (c : ℝ) (i : Fin 4)
      (eq : ∀ s, f s-c = readout (profileState a s) i) : Tendsto f atTop (𝓝 c) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' _ _ lim
    · exact Eventually.of_forall fun _ => norm_nonneg _
    filter_upwards [eventually_ge_atTop (112:ℝ)] with s hs
    rw [Real.norm_eq_abs,eq]
    exact (coord4 _ i).trans (h.decay s hs)
  exact ⟨each a.k 1 0 (fun _ => rfl),each a.p 0 1 (fun s => sub_zero (a.p s)),
    each a.F (1/2) 2 (fun _ => rfl),each a.G (-a.w) 3 (fun s => sub_neg_eq_add (a.G s) a.w)⟩

theorem half_excess :
    Tendsto (fun s => ∫ x in (0:ℝ)..s, excess (a.k x) (a.F x)) atTop (𝓝 (-a.w)) :=
  a.half_line h.origin.1 h.origin.2.1 h.origin.2.2 h.limits.1 h.limits.2.1
    h.limits.2.2.1 h.limits.2.2.2

theorem both_excess :
    Tendsto (fun s => ∫ x in (-s:ℝ)..s, excess (a.k x) (a.F x)) atTop (𝓝 (-2*a.w)) := by
  have lim := h.half_excess.const_mul 2
  rw [show 2*(-a.w) = -2*a.w by ring] at lim
  apply lim.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  obtain ⟨k,p,f,g⟩ := h.parity s
  rw [a.balance hs,a.balance (neg_le_self hs),k,p,f,g,h.origin.1,h.origin.2.1,h.origin.2.2]
  unfold flux
  ring

end Front
end LengthGrowth.RotatingFront.Matching
#print axioms LengthGrowth.RotatingFront.Matching.Front.both_excess
