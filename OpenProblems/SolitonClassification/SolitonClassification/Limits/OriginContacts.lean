import SolitonClassification.Limits.OriginGaps

/-! # Collapsed passages have radius zero at accumulation points -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits

namespace Chain
variable {Y W : ℝ → ℂ} {s t c d : ℝ} (a : Chain Y W)
include a

theorem departure (h : Y c=0) :
    c≤rightEnd W c ∧ W (rightEnd W c)=0 ∧ ‖Y (rightEnd W c)‖=amplitude W c ∧
    ∀ x, c<x → W x=0 → rightEnd W c≤x := by
  by_cases p : W c=0
  · simp only [rightEnd,amplitude,halfSpan,radius,p,norm_zero,sqrt_zero,zero_div,
      add_zero,h,mul_zero]
    exact ⟨le_rfl,trivial,trivial,fun _ i _ => i.le⟩
  have j : c∈centers Y W := ⟨h,norm_pos_iff.mpr p⟩
  exact ⟨(inside j).2.le,(a.endpoints j).2.2.2,(a.end_size j).2,
    fun x i e => (a.cut_left e j).resolve_left ((inside j).1.trans i).not_ge⟩

theorem arrival (h : Y d=0) :
    leftEnd W d≤d ∧ W (leftEnd W d)=0 ∧ ‖Y (leftEnd W d)‖=amplitude W d ∧
    ∀ x, x<d → W x=0 → x≤leftEnd W d := by
  by_cases p : W d=0
  · simp only [leftEnd,amplitude,halfSpan,radius,p,norm_zero,sqrt_zero,zero_div,
      sub_zero,h,mul_zero]
    exact ⟨le_rfl,trivial,trivial,fun _ i _ => i.le⟩
  have j : d∈centers Y W := ⟨h,norm_pos_iff.mpr p⟩
  exact ⟨(inside j).1.le,(a.endpoints j).2.2.1,(a.end_size j).1,
    fun x i e => (a.cut_left e j).resolve_right (i.trans (inside j).2).not_ge⟩

theorem contact_order (l : c<d) (p : Y c=0) (q : Y d=0) : rightEnd W c≤leftEnd W d := by
  by_cases e : W c=0
  · simpa only [rightEnd,halfSpan,radius,e,norm_zero,sqrt_zero,zero_div,add_zero] using
      (a.arrival q).2.2.2 c l e
  by_cases f : W d=0
  · simpa only [leftEnd,halfSpan,radius,f,norm_zero,sqrt_zero,zero_div,sub_zero] using
      (a.departure p).2.2.2 d l f
  exact a.ordered ⟨p,norm_pos_iff.mpr e⟩ ⟨q,norm_pos_iff.mpr f⟩ l

theorem gap_time (l : c<d) (p : Y c=0) (q : Y d=0) (y : ∀ x∈Ioo c d, Y x≠0) :
    volume.real (Ioo c d ∩ radialTimes Y W) = D * |radius W d-radius W c| := by
  obtain ⟨i,h,m,u⟩ := a.departure p
  obtain ⟨j,k,n,v⟩ := a.arrival q
  have g := a.contact_order l p q
  have r (x : ℝ) (b : x∈Ioo (rightEnd W c) (leftEnd W d)) :=
    y x ⟨i.trans_lt b.1,b.2.trans_le j⟩
  have e := a.distance_between_zeros g h k r
  rw [m,n,scaled_radius,scaled_radius,←mul_sub,abs_mul,abs_of_pos D_pos] at e
  have w : (Ioo c d ∩ radialTimes Y W : Set ℝ) =ᵐ[volume]
      Ioc (rightEnd W c) (leftEnd W d) := by
    filter_upwards [(countable_singleton (rightEnd W c)).ae_notMem volume,
      (countable_singleton (leftEnd W d)).ae_notMem volume] with x b f
    refine propext ⟨fun z => ⟨(u _ z.1.1 z.2.1).lt_of_ne (Ne.symm b),v _ z.1.2 z.2.1⟩,?_⟩
    intro z
    have b' : x∈Ioo (rightEnd W c) (leftEnd W d) := ⟨z.1,z.2.lt_of_ne f⟩
    exact ⟨⟨i.trans_lt b'.1,b'.2.trans_le j⟩,
      a.gap_zero h k r (Ioo_subset_Icc_self b'),r x b'⟩
  rw [measureReal_congr w,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr g),e]

end Chain

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Chain.contact_order
#print axioms ClosedSimilarity.Limits.Chain.gap_time
