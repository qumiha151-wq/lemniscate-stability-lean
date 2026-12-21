import LengthGrowth.TwoEnds.JointCorrection

/-! # Projection of the corrected equations onto the two actual intervals -/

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

variable {m : ℝ} {M : ArmModel a}
variable (c : ArmSolver M η) (r : Chart evenA η)
variable (P : SideWindows l a.w) (Q : SideWindows m a.w)

theorem response_diff {V : Submodule ℂ Jet} {A : V →L[ℂ] H} {p : Time V} {q : Time H}
    {g : Forcing} (e : Response A η g p q) : diff A p q = g := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (restrictTime q) (restrictTime (A.compLp p)),
    restrictTime_ae q,restrictTime_ae (A.compLp p),ae_restrict_of_ae (A.coeFn_compLp p),
    ae_restrict_of_ae e.rhs,half_pos] with t d b u k h j
  change (restrictTime q - restrictTime (A.compLp p)) t = _
  rw [d,Pi.sub_apply,b,u,k,h,Edge.data,indicator_of_mem (mem_Ioi.mpr j),add_sub_cancel_right]

def sideLead (M : ArmModel a) (P : SideWindows l a.w) (p : Time Free) (q : Time H)
    (u : Time E) (v : Time H) : Forcing :=
  P.d.win.T (diff M.onArm p q) + P.R.T (P.d.win.T (diff evenA u v))

theorem side_lead_exact (hl : 1 ≤ l) (hw : 0 ≤ a.w) (g : Loads) :
    sideLead M P (c.P (centerLoads P Q g)) (c.Q (centerLoads P Q g))
      (r.P (endLoad P g)) (r.Q (endLoad P g)) = observe P.R g.1 := by
  rw [sideLead,response_diff (c.response _),diff_chart]
  change P.d.win.T (realLoad (P.d.splitOp.T g.1)) +
    P.R.T (P.d.win.T (realLoad (P.R.T (g.1 - P.d.splitOp.T g.1)))) = _
  rw [P.d.splitOp.real,P.R.real,map_sub,P.d.splitOp.real]
  exact partition P.R P.d.splitOp P.d.win (fun t => hl.trans (length_min hw _ t)) (realLoad g.1)

def SideEquation (M : ArmModel a) (P : SideWindows l a.w)
    (p : Time Free) (q : Time H) (u : Time E) (v : Time H) (g : Forcing) : Prop :=
  observe P.R (sideLead M P p q u v + P.error M.perturb (p,u)) = observe P.R g

theorem side_equation (hl : 1 ≤ l) (hw : 0 ≤ a.w) (f : Loads) (g : Forcing)
    (h : f.1 + oneError c r P Q f = g) :
    SideEquation M P (c.P (centerLoads P Q f)) (c.Q (centerLoads P Q f))
      (r.P (endLoad P f)) (r.Q (endLoad P f)) g := by
  unfold SideEquation
  rw [side_lead_exact c r P Q hl hw,← h,map_add,observe_idem,map_add]
  rfl

theorem both_equations (hl : 1 ≤ l) (hm : 1 ≤ m) (hw : 0 ≤ a.w)
    (d : Correction c r P Q) (g : Loads) :
    let f := d.S g
    let j := centerLoads P Q f
    SideEquation M P (c.P j) (c.Q j) (r.P (endLoad P f)) (r.Q (endLoad P f)) g.1 ∧
      SideEquation M Q (c.P j.swap) (c.Q j.swap)
        (r.P (endLoad Q f.swap)) (r.Q (endLoad Q f.swap)) g.2 :=
  by
    have one := side_equation c r P Q hl hw (d.S g) g.1 (d.right g)
    have two := side_equation c r Q P hm hw (d.S g).swap g.2 (d.left g)
    rw [swap_center] at two
    exact ⟨one,two⟩

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.side_lead_exact
#print axioms LengthGrowth.TwoEnds.side_equation
#print axioms LengthGrowth.TwoEnds.both_equations
