import LengthGrowth.ActualFlow.ReadCriterion
import LengthGrowth.ActualFlow.ReadHighEstimate

/-! A general way to set aside an already controlled part of the source.
The high-order term can then be removed on any ball satisfying the
explicit two smallness conditions below. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a : Profile} {R η C K ρ M N : ℝ} {k w v : ℝ → ℝ}
variable {D J F T : ℝ}

namespace ReadFamily

variable (S : ReadFamily a R D η K M N J ρ F T)
variable {g j : Forcing} {t : ℝ}


theorem fits {r : ℝ}
    (hradius : Real.sqrt R * r ≤ readRadius D a.w η K M N J ρ / 2) (hg : ‖g‖ ≤ r) :
    readBall a R D η K M N J ρ g :=
  (mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg _)).trans hradius

theorem split_criterion (ha : Matching.Front a) {r : ℝ}
    (hr : 0 < r) (hradius : Real.sqrt R * r ≤ readRadius D a.w η K M N J ρ / 2)
    (f p : Forcing → ℝ → ℝ → ℝ) (he : ∀ g, S.source g = f g - p g)
    (hm : ∀ g, ‖g‖ ≤ r → ∀ᵐ t ∂half, MemLp (p g t) 2 (endMeasure (lengthAt R a.w t)))
    (hp : sourceBudget R a.w η (p 0) (r/4))
    (hp' : ∀ g j : Forcing, ‖g‖ ≤ r → ‖j‖ ≤ r →
      sourceBudget R a.w η (p g - p j) (‖g-j‖/4))
    (hf : sourceBudget R a.w η (f 0) (r/4))
    (hf' : ∀ g j : Forcing, ‖g‖ ≤ r → ‖j‖ ≤ r →
      sourceBudget R a.w η (f g - f j) (‖g-j‖/4)) :
    ∃! g : Forcing, S.solves r g := by
  have h (g : Forcing) (hg : ‖g‖ ≤ r) :
      ∀ᵐ t ∂half, MemLp (f g t) 2 (endMeasure (lengthAt R a.w t)) := by
    have he' := (eq_sub_iff_add_eq.mp (he g)).symm
    rw [he']
    filter_upwards [S.source_mem (fits hradius hg),hm g hg] with t ht hu
    exact ht.add hu
  refine S.criterion ha hr hradius (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) ?_ ?_
  · have hz : ‖(0:Forcing)‖ ≤ r := by simpa using hr.le
    rw [he,show (1-1/2)*r = r/2 by ring]
    rw [show r/4 = r/2/2 by ring] at hf hp
    exact hf.sub_half hp (h _ hz) (hm _ hz) (by positivity)
  intro g j hg hj
  have h₁ := hf' g j hg hj
  have h₂ := hp' g j hg hj
  rw [show ‖g-j‖/4 = ‖g-j‖/2/2 by ring] at h₁ h₂
  rw [he,he,sub_sub_sub_comm,show 1/2*‖g-j‖ = ‖g-j‖/2 by ring]
  refine h₁.sub_half h₂ ?_ ?_ (by positivity)
  · filter_upwards [h _ hg,h _ hj] with t hu hv using hu.sub hv
  · filter_upwards [hm _ hg,hm _ hj] with t hu hv using hu.sub hv

theorem low_formula (hg : readBall a R D η K M N J ρ g) :
    ∀ᵐ t ∂half, ∀ᵐ x ∂endMeasure (lengthAt R a.w t),
      S.low g t x = readSource a (lengthAt R a.w t) (S.offset g t) (S.u g t) x 0 := by
  filter_upwards [S.init.P.pathJet_identify S.init.modes S.domain.long
    S.domain.ready.speed.le g] with t ht
  filter_upwards [ht] with x hx
  have he : S.init.P.pathJet g t 4 x = iteratedDeriv 4 (S.u g t) x := hx 4
  simp only [low,Pi.add_apply,principal,factor,top,he,source]
  have hl := S.domain.long.trans (length_min S.domain.ready.speed.le R t)
  rw [readSource_eq a hl ((S.law hg).small t)]
  simp only [readSource,readGap]
  ring

theorem lower_criterion (ha : Matching.Front a) {r : ℝ}
    (hr : 0 < r) (hradius : Real.sqrt R * r ≤ readRadius D a.w η K M N J ρ / 2)
    (hs : (64/R) * S.amount 0 ≤ r/4)
    (hc : topCost D a.w η K M N J / R ≤ 1/4)
    (hz : sourceBudget R a.w η (S.low 0) (r/4))
    (hlip : ∀ g j : Forcing, ‖g‖ ≤ r → ‖j‖ ≤ r →
      sourceBudget R a.w η (S.low g - S.low j) (‖g-j‖/4)) :
    ∃! g : Forcing, S.solves r g := by
  have hR := zero_lt_one.trans_le S.domain.long
  have hn := S.nonneg 0
  have ht := S.topCost_pos
  refine S.split_criterion ha hr hradius S.low S.principal (fun g => by
    rw [low,add_sub_cancel_right]) (fun g _ => Eventually.of_forall (S.principal_mem g))
    ((S.principal_budget (fits hradius (by simpa using hr.le : ‖(0:Forcing)‖ ≤ r))).mono
      (by positivity) hs) ?_ hz hlip
  intro g j hg hj
  exact (S.principal_difference (fits hradius hg) (fits hradius hj)).mono (by positivity)
    ((mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans_eq (by ring))

end ReadFamily

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.low_formula
#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.lower_criterion
