import Migration.Carrier.TurnDivision.TransverseDivision

/-! # Joint smoothness in the original coordinates, including every turn -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TurnDivision

section
open ChartRegularity OppositeHeat MaterialPhase MaterialPhase.Chart
variable {Φ : Correction.Fields} {t x q : ℝ}

def horizontal (Φ : Correction.Fields) (z : ℝ × ℝ) := (angularStress Φ z.1 z.2).re
def abscissa (Φ : Correction.Fields) (z : ℝ × ℝ) := (angularPoint Φ z.1 z.2).re
def reciprocal (Φ : Correction.Fields) (z : ℝ × ℝ) := (Φ.D z.1 (backQ Φ z.1 z.2))⁻¹

theorem horizontal_eq (Φ : Correction.Fields) (t x : ℝ) :
    horizontal Φ (t,x) = Φ.D t (backQ Φ t x) * -sin (backQ Φ t x) := by
  simp [horizontal,angularStress,pull,Chart.stress,tangent,-Complex.ofReal_sin]

theorem abscissa_eq (Φ : Correction.Fields) (t x : ℝ) :
    abscissa Φ (t,x) = cos (backQ Φ t x) := by
  simp [abscissa,angularPoint,pull,pos,SlowHeat.oval,-Complex.ofReal_cos]

variable (h : Seed Φ)
include h

theorem zero_simple (b : t<0) (e : horizontal Φ (t,x)=0) :
    ∃ r, HasDerivAt (fun y => horizontal Φ (t,y)) r x ∧ r≠0 := by
  rw [horizontal_eq] at e
  have s := neg_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (h.nonzero _ b _))
  have k := slope_nonzero h b s
  rw [h.right b] at k
  exact ⟨_,ChartRecovery.real_derivative (field_x h t b x),k⟩

theorem phase_sine (b : t<0) (x : ℝ) :
    sin (backQ Φ t x) = -horizontal Φ (t,x) * reciprocal Φ (t,x) := by
  rw [horizontal_eq,reciprocal]
  dsimp only
  field_simp [h.nonzero _ b _]

theorem reciprocal_sq (b : t<0) (x : ℝ) :
    horizontal Φ (t,x) ^ 2 * reciprocal Φ (t,x) ^ 2 = 1 - abscissa Φ (t,x) ^ 2 := by
  have e := sin_sq_add_cos_sq (backQ Φ t x)
  rw [phase_sine h b,mul_pow,neg_sq] at e
  rw [abscissa_eq]
  exact eq_sub_of_add_eq e

end

/-! ## Recover the reciprocal metric and both trigonometric functions -/

section
open ChartRegularity OppositeHeat MaterialPhase MaterialPhase.Chart
variable {Φ : Correction.Fields} {t x q : ℝ}

variable (h : Seed Φ)
include h

theorem smooth_coordinates (b : t<0) (x : ℝ) :
    ContDiffAt ℝ ∞ (horizontal Φ) (t,x) ∧ ContDiffAt ℝ ∞ (abscissa Φ) (t,x) := by
  have k := angular_smooth h b x
  exact ⟨Complex.reCLM.contDiff.contDiffAt.comp _ k.2.1,
    Complex.reCLM.contDiff.contDiffAt.comp _ k.1⟩

theorem positive_reciprocal (b : t<0) (x : ℝ) : 0 < reciprocal Φ (t,x) :=
  inv_pos.mpr (h.D_pos b.le _)

theorem reciprocal_smooth (b : t<0) (x : ℝ) :
    ContDiffAt ℝ ∞ (reciprocal Φ) (t,x) := by
  obtain ⟨c,d⟩ := smooth_coordinates h b x
  have h₂ : ContDiffAt ℝ ∞ (fun y => reciprocal Φ y ^ 2) (t,x) := by
    apply cancel_square c (zero_simple h b)
    · filter_upwards [continuousAt_fst.eventually (gt_mem_nhds b)] with y p
      exact ((h.pull_cont h.cinv) _ p y.2).pow 2
    apply (contDiffAt_const (c:=(1:ℝ)) |>.sub (d.pow 2)).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds b)] with y p
    exact reciprocal_sq h p y.2
  apply (h₂.sqrt (pow_ne_zero _ (positive_reciprocal h b x).ne')).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (gt_mem_nhds b)] with y p
  exact (Real.sqrt_sq (positive_reciprocal h p y.2).le).symm

theorem smooth_trig (b : t<0) (x : ℝ) :
    ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => sin (backQ Φ y.1 y.2)) (t,x) ∧
    ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => cos (backQ Φ y.1 y.2)) (t,x) := by
  obtain ⟨c,d⟩ := smooth_coordinates h b x
  refine ⟨?_, d.congr_of_eventuallyEq (Eventually.of_forall fun y =>
    (abscissa_eq Φ y.1 y.2).symm)⟩
  apply (c.neg.mul (reciprocal_smooth h b x)).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (gt_mem_nhds b)] with y p
  exact phase_sine h p y.2

end

/-! ## Recover the lifted phase and its inverse without a global branch choice -/

section
open ChartRegularity OppositeHeat MaterialPhase MaterialPhase.Chart
variable {Φ : Correction.Fields} {t x q : ℝ}

theorem angle_of_pair {U : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (c : ContinuousAt U z)
    (s : ContDiffAt ℝ ∞ (fun y => sin (U y)) z)
    (d : ContDiffAt ℝ ∞ (fun y => cos (U y)) z) :
    ContDiffAt ℝ ∞ U z := by
  let f (y) := U y - U z
  have v : ContDiffAt ℝ ∞ (fun y => sin (f y)) z := by
    simp only [f,sin_sub]
    exact (s.mul contDiffAt_const).sub (d.mul contDiffAt_const)
  have e : f z = 0 := sub_self _
  have u : ContDiffAt ℝ ∞ arcsin (sin (f z)) :=
    Real.contDiffAt_arcsin (by simp [e]) (by simp [e])
  have r : f z ∈ Ioo (-(π/2)) (π/2) := by rw [e]; constructor <;> linarith [pi_pos]
  have a : ContinuousAt f z := c.sub continuousAt_const
  apply ((u.comp z v).add (contDiffAt_const (c:=U z))).congr_of_eventuallyEq
  filter_upwards [a.eventually (isOpen_Ioo.mem_nhds r)] with y p
  change U y = arcsin (sin (f y)) + U z
  rw [arcsin_sin (by linarith [p.1]) p.2.le]
  exact (sub_add_cancel _ _).symm

theorem back_smooth (h : Seed Φ) : SmoothPast (backQ Φ) := by
  intro t b x
  obtain ⟨s,d⟩ := smooth_trig h b x
  exact angle_of_pair (h.back_cont _ b x) s d

theorem grid_smooth (h : Seed Φ) : SmoothPast (grid Φ) := by
  intro t b q
  let x := grid Φ t q
  have c := back_smooth h t b x
  obtain ⟨L,e⟩ := lift_equiv c (h.back_x b x) (inv_ne_zero (h.grid_pos b _).ne')
  have k : ContDiffAt ℝ ∞ (lift (backQ Φ)) (t,x) := contDiffAt_fst.prodMk c
  have u : LeftInvOn (lift (grid Φ)) (lift (backQ Φ)) past :=
    fun z m => Prod.ext rfl (h.right m.1 z.2)
  have v := (MaterialPhase.inverse k e
    (open_past.mem_nhds (show (t,x)∈past from ⟨b,mem_univ _⟩)) u).2.1
  rw [show lift (backQ Φ) (t,x) = (t,q) from Prod.ext rfl (h.left b q)] at v
  exact v.snd

end

/-! ## Joint smoothness of the physical metric, strain and height -/

section
open ChartRegularity OppositeHeat MaterialPhase MaterialPhase.Chart
variable {Φ : Correction.Fields} {t x q : ℝ}

variable (h : Seed Φ)
include h

theorem smooth_metric : SmoothPast Φ.D := by
  intro t b q
  let x := grid Φ t q
  have c : ContDiffAt ℝ ∞ (lift (grid Φ)) (t,q) :=
    contDiffAt_fst.prodMk (grid_smooth h _ b q)
  have d := (reciprocal_smooth h b x).inv (positive_reciprocal h b x).ne'
  apply (d.comp (t,q) c).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (gt_mem_nhds b)] with z p
  simp only [Function.comp_apply,lift,Pi.inv_apply,reciprocal,h.left p,inv_inv]
  rfl

theorem smooth_strain : SmoothPast Φ.b := by
  intro t b q
  have e := smooth_metric h t b q
  apply (((e.pow 2).sub (contDiffAt_const (c:=1))).div_const 2).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (gt_mem_nhds b)] with z p
  change Φ.b z.1 z.2 = (Φ.D z.1 z.2 ^ 2 - 1) / 2
  rw [h.metric_sq (le_of_lt p)]
  ring

theorem smooth_height : SmoothPast Φ.y := by
  intro t b q
  have c : ContDiffAt ℝ ∞ (lift (grid Φ)) (t,q) :=
    contDiffAt_fst.prodMk (grid_smooth h _ b q)
  have d := (angular_smooth h b (grid Φ t q)).1
  apply (Complex.imCLM.contDiff.contDiffAt.comp _ (d.comp (t,q) c)).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (gt_mem_nhds b)] with z p
  change Φ.y z.1 z.2 = (angularPoint Φ z.1 (grid Φ z.1 z.2)).im
  simp [angularPoint,pull,h.left p,pos,SlowHeat.oval]

theorem original_smooth : SmoothPast Φ.y ∧ SmoothPast Φ.b :=
  ⟨smooth_height h,smooth_strain h⟩

end

end TurnDivision

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TurnDivision.zero_simple
#print axioms MigrationGeometry.Carrier.TurnDivision.phase_sine
#print axioms MigrationGeometry.Carrier.TurnDivision.reciprocal_sq
#print axioms MigrationGeometry.Carrier.TurnDivision.reciprocal_smooth
#print axioms MigrationGeometry.Carrier.TurnDivision.smooth_trig
#print axioms MigrationGeometry.Carrier.TurnDivision.angle_of_pair
#print axioms MigrationGeometry.Carrier.TurnDivision.back_smooth
#print axioms MigrationGeometry.Carrier.TurnDivision.grid_smooth
#print axioms MigrationGeometry.Carrier.TurnDivision.smooth_metric
#print axioms MigrationGeometry.Carrier.TurnDivision.smooth_height
#print axioms MigrationGeometry.Carrier.TurnDivision.smooth_strain
#print axioms MigrationGeometry.Carrier.TurnDivision.original_smooth
