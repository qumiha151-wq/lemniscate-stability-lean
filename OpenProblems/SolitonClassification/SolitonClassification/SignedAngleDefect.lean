import SolitonClassification.ZeroTurnCircleRigidity

noncomputable section
open Set MeasureTheory
namespace ClosedSimilarity.LowBending.ClosedFrenetCurve

/-- Between the two extremal labels the preferred sign is positive,
and on the other arc it is negative. The scalar may itself be signed. -/
def twoArcDefect (P x y C:ℝ) (k w:ℝ→ℝ) : ℝ :=
  (∫s in (0:ℝ)..x,(k s+C*w s)^2)+(∫s in x..y,(k s-C*w s)^2)+
    (∫s in y..P,(k s+C*w s)^2)

private theorem expand_square (k w:ℝ→ℝ) (ck:Continuous k) (cw:Continuous w) (C l r:ℝ) :
    (∫s in l..r,(k s+C*w s)^2)=(∫s in l..r,k s^2)+
      2*C*(∫s in l..r,k s*w s)+C^2*(∫s in l..r,w s^2) := by
  have e (s:ℝ) : (k s+C*w s)^2=k s^2+2*C*(k s*w s)+C^2*w s^2 := by ring
  simp_rw [e]
  rw [intervalIntegral.integral_add (f:=fun s=>k s^2+2*C*(k s*w s)) (g:=fun s=>C^2*w s^2)
    (((ck.pow 2).add (continuous_const.mul (ck.mul cw))).intervalIntegrable ..)
    ((continuous_const.mul (cw.pow 2)).intervalIntegrable ..),intervalIntegral.integral_add
    (f:=fun s=>k s^2) (g:=fun s=>2*C*(k s*w s))
    ((ck.pow 2).intervalIntegrable ..) ((continuous_const.mul (ck.mul cw)).intervalIntegrable ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

theorem twoArcDefect_exact {k w G:ℝ→ℝ} (ck:Continuous k) (cw:Continuous w)
    {P:ℝ} (close:G P=G 0) (dG:∀s,HasDerivAt G (k s*w s) s) (x y C:ℝ) :
    twoArcDefect P x y C k w=(∫s in (0:ℝ)..P,k s^2)+
      C^2*(∫s in (0:ℝ)..P,w s^2)-4*C*(G y-G x) := by
  have sum (f:ℝ→ℝ) (cf:Continuous f) :
      (∫s in (0:ℝ)..x,f s)+(∫s in x..y,f s)+(∫s in y..P,f s)=(∫s in (0:ℝ)..P,f s) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable ..) (cf.intervalIntegrable ..),
      intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable ..) (cf.intervalIntegrable ..)]
  have mixed (l r:ℝ) : (∫s in l..r,k s*w s)=G r-G l :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>dG s) ((ck.mul cw).intervalIntegrable ..)
  unfold twoArcDefect
  simp_rw [show ∀s,k s-C*w s=k s+(-C)*w s from fun s=>by ring]
  rw [expand_square _ _ ck cw,expand_square _ _ ck cw,expand_square _ _ ck cw,
    mixed,mixed,mixed,close,←sum (fun s=>k s^2) (ck.pow 2),←sum (fun s=>w s^2) (cw.pow 2)]
  ring

end ClosedSimilarity.LowBending.ClosedFrenetCurve
#print axioms ClosedSimilarity.LowBending.ClosedFrenetCurve.twoArcDefect_exact
