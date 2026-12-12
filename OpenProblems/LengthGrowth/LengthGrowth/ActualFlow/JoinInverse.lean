import LengthGrowth.ActualFlow.JoinStrong
import LengthGrowth.ActualFlow.JoinDefect

/-! A right inverse for the explicit reference equation on the moving
interval. The statement uses only the actual field and the profile. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

open Matching Quarter

/-- Weighted fields encode u through order four and its physical time
derivative at fixed x. The real forcing is padded outside the interval. -/
def Reference (a : Profile) (l : ℝ) (g : Forcing) (Y : Fields) : Prop :=
  ∀ᵐ t ∂half, ∀ᵐ x ∂half, x < lengthAt l a.w t →
    (Y.2 t x - (applyJet (-a.w) (fun i => Y.1 i t x) +
      (core (lengthAt l a.w t) x : ℂ) * defectAt a Y.1 t x)).re = (g t x).re

def Inverse (a : Profile) (η l C : ℝ) : Prop :=
  ∃ S : Forcing →L[ℝ] Fields, ∀ g : Forcing,
    Regular l a.w η (S g) ∧ Estimate (S g) (C * ‖g‖) ∧ Reference a l g (S g)

variable {a : Profile} {K : D →L[ℂ] H} {η l : ℝ}
  {c : Chart (farL a.w + K) η} {r : Chart evenA η}

theorem Coupled.reference (m : Coupled a.w η l K c r) (W : Windows l a.w)
    (hl : 1 ≤ l) (hw : 0 ≤ a.w) (hk : Realization a K) (g : Forcing) :
    Reference a l g (m.solution W g) := by
  let p := c.P (m.left g)
  let q := c.Q (m.left g)
  let u := r.P (m.right g)
  let v := r.Q (m.right g)
  let L := lengthAt l a.w
  have hL (t) : 1 ≤ L t := hl.trans (length_min hw l t)
  filter_upwards [ae_all_iff.mpr (space_formula W.R W.b W.e p u),
    time_formula W.R W.d W.e p q u v,defect_field hk hL W.R W.b W.e p u,m.law g]
    with t hs ht hd he
  filter_upwards [ae_all_iff.mpr hs,ht,hd,he] with x hx hv hk' hg
  intro h
  change (timeField W.R W.d W.e p q u v t x -
    (applyJet (-a.w) (fun i => spaceField W.R W.b W.e p u i t x) +
      (core (L t) x : ℂ) * defectAt a (spaceField W.R W.b W.e p u) t x)).re = _
  rw [hv h,hk',funext (fun i => hx i h)]
  exact hg h

theorem reference_inverse (h : Matching.Front a) (hw : 0 ≤ a.w) (hk : Realization a K)
    (c : Chart (farL a.w + K) η) (r : Chart evenA η) :
    ∃ N C : ℝ, 1 ≤ N ∧ 0 < C ∧ ∀ l : ℝ, N ≤ l → Inverse a η l C := by
  obtain ⟨N,hN,hc⟩ := coupling hw hk.compact c r
  refine ⟨N,fieldBudget c r,hN,fieldBudget_pos c r,fun l hl => ?_⟩
  have h₀ := hN.trans hl
  obtain ⟨m⟩ := hc l hl
  obtain ⟨W⟩ := windows h₀ hw
  exact ⟨m.solution W,fun g => ⟨m.regular W h₀ hw (real_linearization h hk) g,
    m.estimate W h₀ hw g,m.reference W h₀ hw hk g⟩⟩

/-- No spectral, cutoff or compactness hypotheses are required from the user.
One positive weight works uniformly for all sufficiently large initial lengths. -/
theorem moving_inverse :
    ∃ a : Profile, Matching.Front a ∧ 0 < a.w ∧ a.w < 1/8 ∧
      B a.k = 0 ∧ a.k 0 = 0 ∧ deriv (deriv a.k) 0 = 0 ∧
      ∀ ε : ℝ, 0 < ε → ∃ η N C : ℝ, 0 < η ∧ η < ε ∧ η < 1/8 ∧
        1 ≤ N ∧ 0 < C ∧ ∀ l : ℝ, N ≤ l → Inverse a η l C := by
  obtain ⟨a,K,h,lo,hi,eq,e₀,e₂,hK,hg⟩ := full_charts
  refine ⟨a,h,lo,hi,eq,e₀,e₂,fun ε he => ?_⟩
  obtain ⟨η,hp,hu,hb,c,r,_⟩ := hg ε he
  obtain ⟨N,C,hN,hC,hs⟩ := reference_inverse h lo.le hK c r
  exact ⟨η,N,C,hp,hu,hb,hN,hC,hs⟩

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.moving_inverse
