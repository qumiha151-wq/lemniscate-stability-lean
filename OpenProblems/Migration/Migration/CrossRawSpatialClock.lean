import Migration.FourierSourceDerivative

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input

/-- The unrounded order-`m` angular field evaluated in the Riccati
arclength variable. One unit of arclength advances the angle by `beta`. -/
def spatialField (l : List Raw) (den m : ℕ) (t beta y : ℝ) : ℝ :=
  beta^m*((l.map fun a=>a.derivativeTerm m t (beta*y)).sum/(den:ℝ))

theorem rawField_actual_spatial (s : Spec) (l : List Raw) (t y : ℝ)
    (hp : 0<s.rootNum) (hd : 0<s.sourceDen) (hg : 0<s.grid) :
    (rawField s l t (((s.rootDen:ℝ)/s.rootNum)*y)).actual=
      spatialField l s.sourceDen s.order t ((s.rootDen:ℝ)/s.rootNum) y := by
  rw [rawField_actual_derivative _ _ _ _ hp hd hg,unrounded_derivative]
  rfl

theorem spatialField_deriv (l : List Raw) (den m : ℕ) (t beta y : ℝ) :
    HasDerivAt (spatialField l den m t beta) (spatialField l den (m+1) t beta y) y := by
  have ds (x : ℝ) : HasDerivAt (fun v=>(l.map fun a=>a.derivativeTerm m t v).sum)
      (l.map fun a=>a.derivativeTerm (m+1) t x).sum x := by
    induction l with
    | nil => simpa using hasDerivAt_const x (0:ℝ)
    | cons a l ih => exact (a.derivativeTerm_hasDerivAt m t x).add ih
  have lin : HasDerivAt (fun v:ℝ=>beta*v) beta y := by simpa using (hasDerivAt_id y).const_mul beta
  apply (((ds _).div_const (den:ℝ)).comp y lin |>.const_mul (beta^m)).congr_deriv
  dsimp [spatialField]
  rw [pow_succ]
  ring

theorem spatialField_continuous (l : List Raw) (den m : ℕ) (t beta : ℝ) :
    Continuous (spatialField l den m t beta) :=
  continuous_iff_continuousAt.mpr fun y=>(spatialField_deriv l den m t beta y).continuousAt

theorem spatialField_ends (l : List Raw) (den m : ℕ) (t beta : ℝ) (hb : beta≠0) :
    spatialField l den m t beta (2*Real.pi/beta)=spatialField l den m t beta 0 := by
  have h : beta*(2*Real.pi/beta)=2*Real.pi := by field_simp
  have ends (a : Raw) : a.derivativeTerm m t (2*Real.pi)=a.derivativeTerm m t 0 := by
    have hc:=Real.cos_nat_mul_two_pi a.space
    have hs:=Real.sin_nat_mul_two_pi_sub 0 a.space
    simp only [sub_zero,Real.sin_zero,neg_zero] at hs
    simp only [Raw.derivativeTerm,realPart,hc,hs,mul_zero,Real.cos_zero,Real.sin_zero]
  simp only [spatialField,h,mul_zero,ends]

end MigrationGeometry.NormalJacobi.Rounding.Input
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.spatialField_ends
