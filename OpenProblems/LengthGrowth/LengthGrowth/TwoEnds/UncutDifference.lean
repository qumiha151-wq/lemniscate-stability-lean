import LengthGrowth.TwoEnds.RowDifference

/-! # Direct comparison with the full center operator without the gluing cutoff -/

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

variable {f g : ℝ → ℝ → ℝ}

def uncutRow (a : Profile) (A : ℝ) (d : LowJet) (x : ℝ) :=
  exactPart a A d x - armDefect a d x

theorem uncut_slope (h : Matching.Front a) :
    Sized damp (raised (difference a slope)) ∧ Sized level (raised (fun _ => full a slope)) := by
  have k : ContDiff ℝ 1 slope := by unfold slope; fun_prop
  obtain ⟨_,v,D,b,p⟩ := observable h k
  have u : Varies (fun _ => full a slope) :=
    fun _ _ _ => (full_cont h k.continuous).comp continuous_snd
  have y : Varies (difference a slope) :=
    fun L c j => (coeff_varies a k.continuous L c j).sub (u L c j)
  have z : slope (limitState a.w) = 0 := rfl
  simp only [z,sub_zero] at p
  refine ⟨v.raised.sized y.raised,Bounded.sized ?_ u.raised⟩
  refine ⟨D,b,fun A _ x hx => ?_⟩
  rw [raised,abs_mul,abs_of_pos (boost_pos x)]
  refine (mul_le_mul_of_nonneg_left (p x hx.1) (boost_pos _).le).trans ?_
  rw [mul_left_comm,boost,← Real.exp_add]
  exact mul_le_of_le_one_right b.le (Real.exp_le_one_iff.mpr (by linarith [hx.1]))

theorem uncut_small (h : Matching.Front a) : Acts damp (uncutRow a) := by
  have z := (bulk_size h (F := zeroth) (by unfold zeroth; fun_prop)).2.on_level (entry 0)
  have p := (bulk_size h (F := first a.w) (by unfold first; fun_prop)).2.on_level (entry 1)
  have q := (bulk_size h (F := second) (by unfold second; fun_prop)).2.on_level (entry 2)
  obtain ⟨u,v⟩ := uncut_slope h
  obtain ⟨i,j⟩ := bulk_sizes h
  have k := ((small_outer u i).add (small_inner v j)).scale (-2)
  have r : Acts damp (fun A d x => (difference a slope A x : ℂ) * tag d) :=
    (u.on_level contact).congr (fun A _ d x _ _ => pull_weight _ _ _ _)
  apply ((((q.add p).add z).add k).add (r.scale (Complex.ofReal (-a.p 0)))).congr
  intro A hA d x hx _
  have e : accumulate (coeff a bulk) A d x = primitivePart (truncated a A) d x := rfl
  rw [uncutRow,← full_eq h d hx.le,e,bulk_sub h hA d hx.le]
  simp only [exactPart,row,difference,full,coeff,Complex.ofReal_sub]
  ring

end Cut

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Cut.uncut_small
