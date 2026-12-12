import LengthGrowth.ActualFlow.PassScale
import LengthGrowth.ActualFlow.PassBackground
import LengthGrowth.ActualFlow.PassTrace
import LengthGrowth.ActualFlow.ReadJet

/-! Spatial jet on the unit interval. Its components of orders zero
and one are jointly continuous, and all components have measurable
representatives and square integrable spatial slices. -/

noncomputable section
open MeasureTheory Set Filter
namespace LengthGrowth.RotatingFront.Rows.Join.ReadFamily
set_option maxHeartbeats 750000

variable {a : Profile} {R D η K M N J ρ F T : ℝ}
variable (S : ReadFamily a R D η K M N J ρ F T) {g : Forcing}

def unitJet (g : Forcing) (t : ℝ) :=
  passJet a (lengthAt R a.w t) (S.offset g t) (S.init.P.pathJet g t)

def unitBase (g : Forcing) (i : Fin 5) (t z : ℝ) : ℝ :=
  let l := actualQuarter a R (S.offset g) t
  l^i.val * iteratedDeriv i.val (truncated a l) (l*z)

theorem unitBase_cont (hg : readBall a R D η K M N J ρ g) (i : Fin 5) :
    Continuous (Function.uncurry (S.unitBase g i)) := by
  have hl := S.quarter_cont hg
  have hk := truncated_jet_cont a hl (S.quarter_one hg) i.val
  have hx : Continuous (fun p : ℝ × ℝ => actualQuarter a R (S.offset g) p.1 * p.2) :=
    (hl.comp continuous_fst).mul continuous_snd
  exact ((hl.comp continuous_fst).pow i.val).mul (hk.comp (continuous_fst.prodMk hx))

theorem unitJet_meas (hg : readBall a R D η K M N J ρ g) (i : Fin 5) :
    Measurable (fun p : ℝ × ℝ => S.unitJet g p.1 i p.2) := by
  have hl : Continuous (fun p : ℝ × ℝ => lengthAt R a.w p.1) :=
    (length_cont R a.w).comp continuous_fst
  have hj := S.init.P.pathJet_meas S.init.modes g i
  exact (S.unitBase_cont hg i).measurable.add (((hl.pow i.val).measurable).mul
    (hj.comp (continuous_fst.prodMk (hl.mul continuous_snd)).measurable))

theorem unitJet_cont (hg : readBall a R D η K M N J ρ g) (i : Fin 5) (hi : i.val ≤ 1) :
    Continuous (fun p : ℝ × ℝ => S.unitJet g p.1 i p.2) := by
  have hl : Continuous (fun p : ℝ × ℝ => lengthAt R a.w p.1) :=
    (length_cont R a.w).comp continuous_fst
  have hj : Continuous (fun p : ℝ × ℝ => S.init.P.pathJet g p.1 i p.2) := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact S.init.P.path_cont S.init.modes g 0
    · exact S.init.P.path_cont S.init.modes g 1
  exact (S.unitBase_cont hg i).add ((hl.pow i.val).mul
    (hj.comp (continuous_fst.prodMk (hl.mul continuous_snd))))

theorem referenceJet_mem (g : Forcing) (i : Fin 5) (t : ℝ) :
    MemLp (S.init.P.pathJet g t i) 2 (endMeasure (lengthAt R a.w t)) := by
  fin_cases i
  · exact read_mem ((S.init.P.path_cont S.init.modes g 0).uncurry_left t) _
  · exact read_mem ((S.init.P.path_cont S.init.modes g 1).uncurry_left t) _
  · exact read_mem (S.init.P.upper_cont S.init.modes g 0 t) _
  · exact read_mem (S.init.P.upper_cont S.init.modes g 1 t) _
  · exact S.init.P.fourth_mem S.init.modes g t

theorem unitJet_mem (hg : readBall a R D η K M N J ρ g) (i : Fin 5) (t : ℝ) :
    MemLp (S.unitJet g t i) 2 (endMeasure 1) := by
  have hl : 1 ≤ lengthAt R a.w t := S.domain.long.trans (length_min S.domain.ready.speed.le R t)
  exact (read_mem ((S.unitBase_cont hg i).uncurry_left t) 1).add
    ((pass_scale_mem hl (S.referenceJet_mem g i t)).const_mul ((lengthAt R a.w t)^i.val))

end LengthGrowth.RotatingFront.Rows.Join.ReadFamily

#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.unitBase_cont
#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.unitJet_meas
#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.unitJet_cont
#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.referenceJet_mem
#print axioms LengthGrowth.RotatingFront.Rows.Join.ReadFamily.unitJet_mem
