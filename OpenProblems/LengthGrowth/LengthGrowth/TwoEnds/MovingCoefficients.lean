import LengthGrowth.TwoEnds.SpatialProduct

/-! # The moving observables inherit the bounds of the truncated states -/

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

variable {m : ℝ}


open Quarter
namespace Cut
variable {A s : ℝ}

variable {F : (Fin 4 → ℝ) → ℝ}

def difference (a : Profile) (F : (Fin 4 → ℝ) → ℝ) (A x : ℝ) :=
  coeff a F A x - full a F x

def gap (a : Profile) (F : (Fin 4 → ℝ) → ℝ) (A x : ℝ) :=
  coeff a F A x - clipped a F A x

theorem full_cont (h : Matching.Front a) (k : Continuous F) : Continuous (full a F) := by
  apply k.comp
  apply continuous_pi
  intro i
  unfold sample
  split_ifs
  · rw [h.G_formula]
    exact a.smooth.2.2.2.continuous
  exact (contDiff_infty.mp a.smooth.1 i.val).continuous_iteratedDeriv' i.val

theorem coeff_varies (a : Profile) (k : Continuous F) : Varies (coeff a F) :=
  fun _ hc hp => k.comp (sample_cont a hc hp)

theorem clipped_varies (h : Matching.Front a) (k : Continuous F) : Varies (clipped a F) :=
  fun _ hc hp => (core_cont hc hp).mul ((full_cont h k).comp continuous_snd)

theorem Varies.raised {f : ℝ → ℝ → ℝ} (h : Varies f) : Varies (Cut.raised f) := by
  intro L hc hp
  exact (show Continuous (fun z : ℝ × ℝ => boost z.2) by unfold boost; fun_prop).mul (h L hc hp)

theorem bulk_size (h : Matching.Front a) (k : ContDiff ℝ 1 F) :
    Sized level (coeff a F) ∧ Sized damp (difference a F) := by
  obtain ⟨u,v,_⟩ := observable h k
  have p := coeff_varies a k.continuous
  exact ⟨u.sized p,v.tail.sized (fun L c b => (p L c b).sub
    ((full_cont h k.continuous).comp continuous_snd))⟩

theorem gap_size (h : Matching.Front a) (k : ContDiff ℝ 1 F) (z : F (limitState a.w) = 0) :
    Sized damp (gap a F) ∧ Sized damp (raised (gap a F)) ∧
      Sized level (raised (clipped a F)) := by
  have v := clipped_varies h k.continuous
  have e : Varies (gap a F) :=
    fun L c b => (coeff_varies a k.continuous L c b).sub (v L c b)
  obtain ⟨i,j⟩ := clipped_estimates h k z
  exact ⟨i.tail.sized e,i.raised.sized e.raised,j.sized v.raised⟩

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.bulk_size
#print axioms LengthGrowth.TwoEnds.Cut.gap_size
