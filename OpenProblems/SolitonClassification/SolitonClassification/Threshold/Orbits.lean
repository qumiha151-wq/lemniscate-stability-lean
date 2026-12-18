import SolitonClassification.Threshold.Integral
import SolitonClassification.SolitonDilation

/-! # Excursions of a periodic support orbit -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.Threshold

open ClosedSimilarity.PeriodicSupportProfile

variable {a b L : ℝ} (z : PeriodicSupportProfile a b L)

def signedMean := (∫ u in 0..L, z.k u) / L

theorem profile_jet (hL : 0 < L) : Jet L (fun _ => 1) z.k z.v z.force := by
  refine ⟨hL,fun _ => zero_lt_one,continuous_const,z.continuous_force,
    fun u => ?_, fun u => ?_, ?_, ?_⟩
  · simpa using z.dk u
  · exact (z.dv u).congr_deriv (by unfold PeriodicSupportProfile.force; ring)
  · simpa using z.periodic_k 0
  · simpa using z.periodic_v 0

theorem rms (hL : 0 < L) :
    0 < z.curvatureRMS ∧ z.bending = L*z.curvatureRMS^2 := by
  have h := z.bending_pos_of_period hL
  refine ⟨z.curvatureRMS_pos (z.dilation_pos hL) hL,?_⟩
  rw [curvatureRMS,Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hL.ne']

theorem loss_id (hL : 0 < L) (r : ℝ) :
    momentLoss r (len L (fun _ => 1)) (bend L (fun _ => 1) z.k)
      (diss L (fun _ => 1) z.force) (flux L (fun _ => 1) z.k z.force) =
      L*(r^2-z.curvatureRMS^2)*(r^4-2*a) := by
  have h := z.forceSquare_eq
  unfold forceSquare at h
  have hk := (rms z hL).2
  have eq : (∫ u in 0..L, z.k u^2) = z.bending := rfl
  simp only [len,bend,diss,flux,mass,mul_one,intervalIntegral.integral_const,smul_eq_mul,
    sub_zero,z.integral_k_force,eq,h,hk,momentLoss]
  ring

theorem two_sides (hL : 0 < L) (hn : ¬ ∃ q, ∀ u, z.k u = q) :
    (∃ u ∈ Icc 0 L, z.k u < -7*z.curvatureRMS/8) ∧
    (∃ u ∈ Icc 0 L, 7*z.curvatureRMS/8 < z.k u) := by
  have hj := profile_jet z hL
  have hr := (rms z hL).1
  have he := loss_id z hL z.curvatureRMS
  rw [sub_self,mul_zero,zero_mul] at he
  have hnc (q : ℝ) (hc : ∀ u ∈ Icc 0 L, z.k u = q) : False := by
    apply hn
    refine ⟨q,fun u => ?_⟩
    obtain ⟨v,hv,hh⟩ := z.periodic_k.exists_mem_Ico hL u 0
    rw [zero_add] at hv
    exact hh.trans (hc v (Ico_subset_Icc_self hv))
  constructor
  · by_contra! h
    exact hnc _ (hj.constant_of_balance hr h he.le)
  · by_contra! h
    have e : bend L (fun _ => 1) (-z.k) = bend L (fun _ => 1) z.k := by simp [bend]
    have d : diss L (fun _ => 1) (-z.force) = diss L (fun _ => 1) z.force := by simp [diss]
    have p : flux L (fun _ => 1) (-z.k) (-z.force) = flux L (fun _ => 1) z.k z.force := by
      simp [flux]
    have hc := hj.reversed.constant_of_balance hr
      (fun u hu => by simp only [Pi.neg_apply]; linarith [h u hu]) (by rw [e,d,p,he])
    apply hnc (-z.curvatureRMS)
    intro u hu
    have hx := hc u hu
    rw [Pi.neg_apply] at hx
    linarith

end ClosedSimilarity.Threshold

namespace ClosedSimilarity.Threshold

theorem forbidden {a L r u m : ℝ} (ha : 0 < a) (hL : 0 < L) (hu : 0 < u) (hr : u < r)
    (he : r = u + gap*(u-m)) :
    L*(r^2-u^2)*(r^4-2*a) < momentGap r L (m*L) (L*u^2) := by
  have hp := hu.trans hr
  have hx : 0 < r^2-u^2 := by nlinarith
  have hd : 0 < gap := by norm_num [gap]
  calc
    _ ≤ L*(r^2-u^2)*r^4 := by gcongr; linarith
    _ < L*(2*r*(r-u))*r^4 := by
      apply mul_lt_mul_of_pos_right _ (by positivity)
      apply mul_lt_mul_of_pos_left _ hL
      linarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hr.ne')]
    _ = L*(2*r*(gap*(u-m)))*r^4 := by rw [show r-u=gap*(u-m) by linarith]
    _ ≤ _ := by
      unfold momentGap
      linarith only [mul_nonneg
        (show 0 ≤ gap*L*r^4 by positivity) (sq_nonneg (r-u))]

theorem improve {T a u m : ℝ} {k v f : ℝ → ℝ} (c : Jet T (fun _ => 1) k v f)
    (ha : 0 < a) (hu : 0 < u)
    (hm : mass T (fun _ => 1) k = m*T) (hb : bend T (fun _ => 1) k = T*u^2)
    (h : ∀ r : ℝ, momentLoss r (len T (fun _ => 1)) (bend T (fun _ => 1) k)
        (diss T (fun _ => 1) f) (flux T (fun _ => 1) k f) = T*(r^2-u^2)*(r^4-2*a))
    (hc : ∃ t ∈ Icc 0 T, k t < -7*u/8) :
    ∃ t ∈ Icc 0 T, k t < -7 * (u + gap*(u-m)) / 8 := by
  let r := u + gap*(u-m)
  rcases le_or_gt r u with hru|hru
  · obtain ⟨t,ht,hk⟩ := hc
    exact ⟨t,ht,lt_of_lt_of_le hk (by dsimp [r] at hru; linarith)⟩
  by_contra! hn
  have hl := c.inequality (hu.trans hru) hn
  rw [h r,hm,hb,show len T (fun _ => 1) = T by simp [len]] at hl
  exact (forbidden ha c.period hu hru rfl).not_ge hl

open ClosedSimilarity.PeriodicSupportProfile

variable {a b L : ℝ} (z : PeriodicSupportProfile a b L)

/-- Both excursions exceed seven eighths of the RMS plus an explicit
term depending on the signed mean. The sum eliminates the signed mean. -/
theorem excursions (hL : 0 < L) (hn : ¬ ∃ q, ∀ u, z.k u = q) :
    (∃ p ∈ Icc 0 L, z.k p <
      -7 * (z.curvatureRMS + gap*(z.curvatureRMS - signedMean z)) / 8) ∧
    (∃ q ∈ Icc 0 L, 7 * (z.curvatureRMS + gap*(z.curvatureRMS + signedMean z)) / 8
      < z.k q) := by
  have j := profile_jet z hL
  have ha := z.dilation_pos hL
  obtain ⟨hu,hb⟩ := rms z hL
  have hm : mass L (fun _ => 1) z.k = signedMean z * L := by
    simp only [mass,mul_one,signedMean,div_mul_cancel₀ _ hL.ne']
  have hq : bend L (fun _ => 1) z.k = L*z.curvatureRMS^2 := by
    simpa only [bend,mass,mul_one,bending] using hb
  obtain ⟨lo,hi⟩ := two_sides z hL hn
  refine ⟨improve j ha hu hm hq (loss_id z hL) lo,?_⟩
  have em : mass L (fun _ => 1) (-z.k) = -signedMean z * L := by
    rw [neg_mul,←hm]
    simp only [mass,Pi.neg_apply,neg_mul,intervalIntegral.integral_neg]
  have eb : bend L (fun _ => 1) (-z.k) = L*z.curvatureRMS^2 := by simpa [bend] using hq
  have eq := improve j.reversed ha hu em eb (fun r => by
    simpa [bend,diss,flux] using loss_id z hL r) (by
      obtain ⟨t,ht,h⟩ := hi
      exact ⟨t,ht,by rw [Pi.neg_apply]; linarith⟩)
  obtain ⟨q,hq,hh⟩ := eq
  rw [Pi.neg_apply,sub_neg_eq_add] at hh
  exact ⟨q,hq,by linarith⟩

end ClosedSimilarity.Threshold

namespace ClosedSimilarity.Threshold

open ClosedSimilarity.PeriodicSupportProfile

variable {a b L : ℝ} (z : PeriodicSupportProfile a b L)

theorem large_span (hL : 0 < L) (hn : ¬ ∃ q, ∀ u, z.k u = q) :
    ∃ p ∈ Icc 0 L, ∃ q ∈ Icc 0 L,
      7/4 * (1+gap) * z.curvatureRMS < z.k q-z.k p := by
  obtain ⟨⟨p,hp,hk⟩,⟨q,hq,hl⟩⟩ := excursions z hL hn
  exact ⟨p,hp,q,hq,by linarith only [hk,hl]⟩

/-- A nontrivial closed support orbit either describes a centered round
profile or makes two opposite, strict excursions during every period. -/
theorem dichotomy (hL : 0 < L) :
    (∃ c : ℝ, c ≠ 0 ∧ c^4 = 2*a ∧ (∀ t, z.k t = c) ∧
       (∀ t, z.v t = 0) ∧ (∀ t, z.p t = -1/c) ∧ (∀ t, z.q t = 0)) ∨
    ((∃ p ∈ Icc 0 L, z.k p < -7*z.curvatureRMS/8) ∧
      (∃ q ∈ Icc 0 L, 7*z.curvatureRMS/8 < z.k q) ∧
      (∃ p ∈ Icc 0 L, ∃ q ∈ Icc 0 L,
        7/4 * (1+gap)*z.curvatureRMS < z.k q-z.k p)) := by
  by_cases h : ∃ r, ∀ u, z.k u = r
  · left
    obtain ⟨r,hr⟩ := h
    apply z.one_sign_centered_circle_of_period hL
    rcases le_total 0 r with h|h
    · exact Or.inl (fun t => by rw [hr];exact h)
    · exact Or.inr (fun t => by rw [hr];exact h)
  · obtain ⟨lo,hi⟩ := two_sides z hL h
    exact Or.inr ⟨lo,hi,large_span z hL h⟩

end ClosedSimilarity.Threshold

#print axioms ClosedSimilarity.Threshold.profile_jet
#print axioms ClosedSimilarity.Threshold.loss_id
#print axioms ClosedSimilarity.Threshold.two_sides
#print axioms ClosedSimilarity.Threshold.excursions
#print axioms ClosedSimilarity.Threshold.large_span
#print axioms ClosedSimilarity.Threshold.dichotomy
