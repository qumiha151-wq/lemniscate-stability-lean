import LengthGrowth.TwoEnds.ArmSpatial
import LengthGrowth.ActualFlow.JoinTraced

/-! # Zero extension and the continuous three-entry trace on a moving arm -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

open Join
variable {L : ℝ → ℝ} {w l : ℝ}

variable {M : ArmModel a}
variable (P : SideWindows l w) (p : Time Free) (q : Time H) (u : Time E) (v : Time H)

namespace SideWindows
variable (hL : ∀ t, 1 ≤ lengthAt l w t)
include hL

theorem space_out (i : Fin 5) :
    ∀ᵐ t ∂half, ∀ᵐ x ∂half, lengthAt l w t ≤ x → P.space p u i t x = 0 := by
  have h : Reads (P.b.T i p) (fun t x => cutJet (lengthAt l w t) x (piece p t x) i) := P.b.formula i p
  have k : Reads (P.e.T i u) (fun t y => cutJet (lengthAt l w t) y (piece u t y) i) := P.e.formula i u
  filter_upwards [h.add ((k.reflect P.R).mul ((-1:ℂ)^i.val))] with t ht
  filter_upwards [ht] with x hx
  intro hl
  have hr : 3 * lengthAt l w t / 4 ≤ x := by linarith [hL t]
  rw [space, hx, if_neg (not_lt.mpr hl), cutJet_right (hL t) hr, Pi.zero_apply,
    mul_zero, add_zero]

theorem time_out :
    ∀ᵐ t ∂half, ∀ᵐ x ∂half, lengthAt l w t ≤ x → P.time p q u v t x = 0 := by
  have k : Reads (P.e.T 1 u) (fun t y => cutJet (lengthAt l w t) y (piece u t y) 1) := P.e.formula 1 u
  have h := (rate_reads P.d p q).add (((rate_reads P.d u v).add (k.mul (w:ℂ))).reflect P.R)
  filter_upwards [h] with t ht
  filter_upwards [ht] with x hx
  intro hl
  have hr : 3 * lengthAt l w t / 4 ≤ x := by linarith [hL t]
  rw [time, hx, if_neg (not_lt.mpr hl), rate_out (hL t) w (Or.inr hr),
    cutoff_zero (hL t) hr]
  simp


variable {p u}

theorem traced {f g : ℝ → Fin 3 → H} (hp : LowTrace p f) (hu : LowTrace u g) :
    ∃ U : ℝ → Fin 3 → H, Continuous U ∧
      (∀ t, ‖U t‖ ≤ 4 * bound * (‖f t‖ + ‖g t‖)) ∧
      (∀ᵐ t ∂half, ∀ i, U t i = P.space p u (lowIndex i) t) := by
  obtain ⟨b⟩ := window (length_cont l w) hL
  refine ⟨fun t => b.paste t (f t) (g t), b.paste_path (length_cont l w) hp.1 hu.1,
    fun t => b.paste_bound t (f t) (g t), ?_⟩
  filter_upwards [ae_restrict_of_ae (b.jet hp),ae_restrict_of_ae (b.jet hu),
    ae_all_iff.mpr (P.space_eq p u),ae_all_iff.mpr (P.space_out p u hL)] with t ht he hs ho
  intro i
  apply Lp.ext
  filter_upwards [b.paste_ae t (f t) (g t), ht, mirror_eventually (lengthAt l w t) he,
    hs (lowIndex i),ho (lowIndex i),b.zero_out t (hL t) (f t)] with x ha hj hk hx hout hz
  rw [ha i]
  rcases lt_or_ge x (lengthAt l w t) with h | h
  · rw [if_pos h,hj i,hk h i,hx h]
    rfl
  · rw [if_neg (not_lt.mpr h),mul_zero,add_zero,hout h]
    exact hz (by linarith [hL t]) i

end SideWindows

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.SideWindows.space_out
#print axioms LengthGrowth.TwoEnds.SideWindows.time_out
#print axioms LengthGrowth.TwoEnds.SideWindows.traced
