import SolitonClassification.StressMoments

noncomputable section
namespace ClosedSimilarity.SlowStress

/-- The eccentricity variable decreases from infinity to zero on the open
interval of noncircular, nondegenerate axis ratios. -/
def ellipseVariable (t : ℝ) := (1-t^2)^2/(4*t^2)

theorem ellipse_injective {t s : ℝ} (ht : t∈Set.Ioo (0:ℝ) 1)
    (hs : s∈Set.Ioo (0:ℝ) 1) (eq : ellipseVariable t=ellipseVariable s) :
    t=s := by
  have a:=ht.1
  have b:=hs.1
  unfold ellipseVariable at eq
  have h : (t-s)*(t+s)*(t*s-1)*(t*s+1)=0 := by
    field_simp at eq
    linarith only [eq]
  have st : t*s<1 := (mul_lt_mul_of_pos_left hs.2 a).trans_le (by simpa using ht.2.le)
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right
    (by positivity))).resolve_right (sub_ne_zero.mpr st.ne))).resolve_right (by positivity))

theorem ellipse_surjective {z : ℝ} (hz : 0<z) :
    ∃! t, t∈Set.Ioo (0:ℝ) 1 ∧ ellipseVariable t=z := by
  let y:=Real.sqrt z
  let t:=Real.sqrt (1+z)-y
  have yp:0<y:=Real.sqrt_pos.2 hz
  have ys:y^2=z:=Real.sq_sqrt hz.le
  have hp:0<t:=sub_pos.mpr (Real.sqrt_lt_sqrt hz.le (by linarith))
  have eq : 1-t^2=2*y*t := by
    have sq : (t+y)^2=1+z := by
      dsimp only [t]
      rw [sub_add_cancel,Real.sq_sqrt (by positivity)]
    linarith only [sq,ys]
  have hit : t∈Set.Ioo (0:ℝ) 1 :=
    ⟨hp,by nlinarith only [eq,mul_pos yp hp,sq_nonneg (t-1)]⟩
  have val : ellipseVariable t=z := by
    unfold ellipseVariable
    rw [eq]
    field_simp
    linarith only [congrArg (fun a=>a*t^2) ys,ys]
  refine ⟨t,⟨hit,val⟩,?_⟩
  intro s h
  exact ellipse_injective h.1 hit (h.2.trans val.symm)

def driftSlope (g : ℝ) := 3*g*(23/36-7*g^2/4)
def driftOffset (g h : ℝ) := (2*h+14*g^3)/3

/-- Scalar mean of the second drift after the trigonometric integration. -/
theorem drift_combination (g h z : ℝ) :
    let A1 := -4*h/3-2*g+58*g^3/15
    let A2 := 1/3+9*g^2/5
    let A3 := 5/18+9*g^2/10
    let B1 := -g/3-3*g^3
    let B2 := 2/9-12*g^2/5
    let B3 := 1/6-43*g^2/30
    (A1+B1+3*g*(A3+3*B3))/2+(3*A2+5*A3+B2+15*B3)/8*(3*g*z) =
       -driftOffset g h + driftSlope g*z := by
  dsimp only [driftOffset,driftSlope]
  ring

theorem positive_drift {g h : ℝ} (gp : 0<g) (hh : 0≤h) (gm : g^2≤1/3) :
    0<driftSlope g ∧ 0<driftOffset g h := by
  unfold driftSlope driftOffset
  exact ⟨mul_pos (by positivity) (by linarith only [gm]), by positivity⟩

/-- Exactly one noncircular shape parameter cancels the averaged drift. -/
theorem selected_axis_ratio {g h : ℝ} (gp : 0<g) (hh : 0≤h) (gm : g^2≤1/3) :
    ∃! t, t∈Set.Ioo (0:ℝ) 1 ∧
      -driftOffset g h + driftSlope g*ellipseVariable t=0 := by
  obtain ⟨bp,dp⟩:=positive_drift gp hh gm
  obtain ⟨t,⟨hit,eq⟩,unique⟩:=ellipse_surjective (div_pos dp bp)
  refine ⟨t,⟨hit,?_⟩,?_⟩
  · linarith only [(eq_div_iff bp.ne').mp eq]
  intro s hs
  apply unique
  exact ⟨hs.1,(eq_div_iff bp.ne').mpr (by linarith only [hs.2])⟩

end ClosedSimilarity.SlowStress
#print axioms ClosedSimilarity.SlowStress.selected_axis_ratio
