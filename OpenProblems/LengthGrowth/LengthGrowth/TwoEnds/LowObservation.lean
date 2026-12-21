import LengthGrowth.TwoEnds.LeadingSolution
import LengthGrowth.ActualFlow.ReadEvery

/-! # Recovering low rows without imposing a condition at the center -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows
open Join Quarter Cut Closing
open Real
open LengthGrowth.Inflections
namespace Motion

variable {a : Profile} {R m l w A B C η s t : ℝ} {n : ℤ}
variable {u v : ℝ → ℝ} {d : LowJet}

variable {L : ℝ → ℝ}

variable {x y : Sources}


variable {f g : H} {Y : Fields} {p : ℝ → LowJet} {i : Fin 2}

def observe (f g : H) (s : ℝ) :=
  (rep f g 0).re + readPrimitive g s

theorem observe_eq (f g : H) (hs : 0 ≤ s) : observe f g s = (rep f g s).re := by
  simp [observe,read_prim,rep,max_eq_left hs,prim]

theorem observe_cont :
    Continuous (fun z : (H × H) × ℝ => observe z.1.1 z.1.2 z.2) :=
  (Complex.continuous_re.comp ((rep_cont 0 le_rfl).comp continuous_fst)).add
    (read_cont.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

theorem observe_sub (f g u v : H) (hs : 0 ≤ s) :
    observe (f-u) (g-v) s = observe f g s - observe u v s := by
  rw [observe_eq _ _ hs,observe_eq _ _ hs,observe_eq _ _ hs]
  have e := rep_add (f-u) (g-v) u v s hs
  rw [sub_add_cancel,sub_add_cancel] at e
  rw [← Complex.sub_re,← eq_sub_iff_add_eq.mpr e.symm]

def row (d : LowJet) (i : Fin 2) : ℝ → ℝ := observe (d i.castSucc) (d i.succ)

theorem row_joint (h : Continuous p) (i : Fin 2) :
    Continuous (fun z : ℝ × ℝ => row (p z.1) i z.2) :=
  observe_cont.comp ((((_root_.continuous_apply i.castSucc).comp h).prodMk
    ((_root_.continuous_apply i.succ).comp h)).comp continuous_fst |>.prodMk continuous_snd)

theorem row_cont (d : LowJet) (i : Fin 2) : Continuous (row d i) :=
  observe_cont.comp ((continuous_const (y := (d i.castSucc,d i.succ))).prodMk continuous_id')

theorem row_sub (d e : LowJet) (i : Fin 2) (hs : 0 ≤ s) :
    row (d-e) i s = row d i s - row e i s :=
  observe_sub _ _ _ _ hs

end Motion

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.Motion.observe_eq
#print axioms LengthGrowth.TwoEnds.Motion.row_joint
#print axioms LengthGrowth.TwoEnds.Motion.row_sub
