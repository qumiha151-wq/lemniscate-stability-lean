import Migration.Carrier.OppositeHeat.TurnAndMean

/-! # Joint smoothness in the metric coordinate for the fixed solution -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace OppositeHeat

section
open Smoothing ChartRegularity MaterialPhase MaterialPhase.Chart
variable {a b t x q : ℝ} {j : ℕ} {Φ : Correction.Fields}
variable {X V : ℝ → ℝ → ℂ} {f g : ℝ → ℝ → ℝ}

theorem product_rows (u : Rows a b j X) (v : Rows a b j V) :
    Rows a b j (fun t x => X t x * V t x) :=
  (u.pair v).map (fun y => y.1*y.2) (fun _ _ _ => contDiffAt_fst.mul contDiffAt_snd)

theorem square_rows (u : Rows a b j X) :
    Rows a b j (fun t x => X t x ^ 2) :=
  u.map (fun y => y^2) (fun _ _ _ => contDiffAt_id.pow _)

theorem cast_rows (u : Rows a b j f) : Rows a b j (fun t x => (f t x:ℂ)) :=
  u.map Complex.ofReal (fun _ _ _ => Complex.ofRealCLM.contDiff.contDiffAt)

theorem real_rows (u : Rows a b j X) : Rows a b j (fun t x => (X t x).re) :=
  u.map Complex.re (fun _ _ _ => Complex.reCLM.contDiff.contDiffAt)

theorem conjugate_rows (u : Rows a b j X) : Rows a b j (fun t x => conj (X t x)) :=
  u.map (starRingEnd ℂ) (fun _ _ _ => Complex.conjCLE.contDiff.contDiffAt)

theorem quotient_rows (u : Rows a b j f) (v : Rows a b j g)
    (e : ∀ t∈Ioo a b, ∀ x, g t x≠0) : Rows a b j (fun t x => f t x / g t x) := by
  simp only [div_eq_mul_inv]
  exact u.mul (v.inv e)

theorem derivative_rows (p : b<0) (d : DQ X V) (u : Rows a b j X) : Rows a b j V :=
  u.partial.congr fun _ e x => (d _ (e.2.trans p) x).deriv.symm

theorem integrated_rows (p : b<0) (d : DQ f g) (u : Rows a b j g)
    (v : Rows a b j (fun t _ => f t 0)) : Rows a b j f := by
  apply (u.integral.add v).congr
  intro t k x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => d t (k.2.trans p) y)
    ((u.space k).intervalIntegrable _ _),sub_add_cancel]

/-- All spatial derivatives, with joint regularity through order j, for the four
fields evolved in the reciprocal metric coordinate. -/
structure Level (a b : ℝ) (j : ℕ) (Φ : Correction.Fields) : Prop where
  sign : b<0
  u : Rows a b j (ratio Φ)
  w : Rows a b j (angularStress Φ)
  c : Rows a b j (fun t _ => factor Φ t)
  pt : Rows a b j (angularPoint Φ)

end

/-! ## Regularity of the coefficients from a single turn -/

section
open Smoothing ChartRegularity MaterialPhase MaterialPhase.Chart
variable {a b t x q : ℝ} {j : ℕ} {Φ : Correction.Fields}
variable {X V : ℝ → ℝ → ℂ} {f g : ℝ → ℝ → ℝ}
open ArcGauge

theorem initial_level (h : Seed Φ) (p : b<0) : Level a b 0 Φ := by
  refine ⟨p,ratio_rows h p,field_rows h p,
    start_rows (fun _ _ _ _ => slab_fixed (time_strip p h.cFactor)),?_⟩
  apply start_rows
  intro c _ l j
  have d : Continuous (family c b (angularPoint Φ)) :=
    strip_cont p (h.pull_cont h.pos_first.cont)
  cases j with
  | zero => exact slab_zero d
  | succ j =>
    apply slab_succ (g:=angularTangent Φ) d (fun _ e => point_x h _ (e.2.trans_lt p))
    have C : Slab c b j (fun t _ => ChartRegularity.factor Φ t) :=
      slab_fixed (time_strip p h.cFactor)
    have I := C.map (H:=fun y => y⁻¹)
      (fun _ e _ => contDiffAt_id.inv (h.factor_pos (e.2.trans_lt p)).ne')
    have V := I.map (H:=Complex.ofReal) (fun _ _ _ => Complex.ofRealCLM.contDiff.contDiffAt)
    unfold angularTangent
    simp only [div_eq_mul_inv,←Complex.ofReal_inv]
    exact ((field_slab h l p j).pair V).map (H:=fun y => y.1 * y.2)
      (fun _ _ _ => contDiffAt_fst.mul contDiffAt_snd)

namespace Level
variable (v : Level a b j Φ) (h : Seed Φ)
include v

theorem slope : Rows a b j (fieldSlope Φ) := product_rows v.u v.w

include h

theorem derivative : Rows a b j (ratioX Φ) :=
  derivative_rows v.sign h.ratio_first.space v.u

theorem alpha : Rows a b j (fun t _ => dilation Φ t) := by
  apply (((Rows.const 0).sub (v.c.mul ((real_rows v.slope).at_point 0)))).congr
  intro t e x
  rw [zero_sub,scale_origin h (e.2.trans v.sign)]

theorem rest : Rows a b j (restingRate Φ) := by
  have C := square_rows (cast_rows v.c)
  exact (product_rows C (conjugate_rows (v.derivative h))).add
    ((cast_rows (v.alpha h)).add (product_rows C (conjugate_rows (square_rows v.u))))

theorem anchor : Rows a b j (fun t _ => angularSpeed Φ t 0) := by
  have N := (real_rows (product_rows (v.rest h) v.w)).at_point 0
  have D := (real_rows v.slope).at_point 0
  apply (quotient_rows ((Rows.const 0).sub N) D
    (fun t e _ => slope_origin h (e.2.trans v.sign))).congr
  intro t e x
  rw [zero_sub,speed_origin h (e.2.trans v.sign)]

end Level

end

/-! ## Joint regularity of the speed and of both fluxes -/

section
open Smoothing ChartRegularity MaterialPhase MaterialPhase.Chart
variable {a b t x q : ℝ} {j : ℕ} {Φ : Correction.Fields}
variable {X V : ℝ → ℝ → ℂ} {f g : ℝ → ℝ → ℝ}

namespace Level
variable (v : Level a b j Φ) (h : Seed Φ)
include v h

theorem generation : Rows a b j (production Φ) :=
  ((Rows.const 2).mul (v.alpha h)).add
    (((Rows.const 2).mul (v.c.pow 2)).mul (real_rows (square_rows v.u)))

theorem log_rate : Rows a b j (fun t _ => factorT Φ t / factor Φ t) :=
  (((v.generation h).integral.at_point (2*π)).div_const (2*π)).congr
    (fun _ e _ => rate_average h (e.2.trans v.sign))

theorem clock : Rows a b j (fun t _ => factorT Φ t) :=
  ((v.log_rate h).mul v.c).congr (fun _ e _ =>
    (div_mul_cancel₀ _ (h.factor_pos (e.2.trans v.sign)).ne').symm)

theorem source : Rows a b j (speedSource Φ) :=
  (((Rows.const 2).mul (v.alpha h)).sub (v.log_rate h)).add
    (((Rows.const 2).mul (v.c.pow 2)).mul (real_rows (square_rows v.u)))

theorem speed : Rows a b j (angularSpeed Φ) := by
  have w := ((Rows.const 2).mul (v.c.pow 2)).mul (real_rows v.u)
  have s := integrated_rows v.sign h.speed_equation (v.source h) ((v.anchor h).sub (w.at_point 0))
  exact (s.add w).congr (fun _ _ _ => (sub_add_cancel _ _).symm)

theorem flux : Rows a b j (ratioFlux Φ) :=
  ((v.rest h).add (product_rows (cast_rows (v.speed h)) v.u)).congr
    (fun _ e => flux_split h (e.2.trans v.sign))

theorem motion : Rows a b j (angularVelocity Φ) := by
  have y : Rows a b j (angularTangent Φ) := by
    unfold angularTangent
    simp only [div_eq_mul_inv,←Complex.ofReal_inv]
    exact product_rows v.w (cast_rows (v.c.inv (fun _ e _ => (h.factor_pos (e.2.trans v.sign)).ne')))
  exact ((product_rows (cast_rows (v.speed h)) y).sub
    (product_rows (cast_rows (v.alpha h)) v.pt)).sub (product_rows (cast_rows v.c) v.slope)

end Level

end

/-! ## Recover every time derivative by differentiating the closed equations -/

section
open Smoothing ChartRegularity MaterialPhase MaterialPhase.Chart
variable {a b t x q : ℝ} {j : ℕ} {Φ : Correction.Fields}
variable {X V : ℝ → ℝ → ℂ} {f g : ℝ → ℝ → ℝ}

theorem Level.next (v : Level a b j Φ) (h : Seed Φ) : Level a b (j+1) Φ := by
  have k := v.flux h
  refine ⟨v.sign, v.u.gain (derivative_rows v.sign h.ratio_conservation k) ?_,
    v.w.gain (product_rows k v.w) ?_, v.c.gain (v.clock h) ?_,
    v.pt.gain (v.motion h) ?_⟩
  · exact fun _ e => h.ratio_first.time _ (e.2.trans v.sign)
  · exact fun _ e => field_t h _ (e.2.trans v.sign)
  · exact fun _ e _ => h.factor_t (e.2.trans v.sign)
  · exact fun _ e => point_t h _ (e.2.trans v.sign)

theorem levels (h : Seed Φ) (p : b<0) (k : ℕ) : Level a b k Φ := by
  induction k with
  | zero => exact initial_level h p
  | succ j ih => exact ih.next h

theorem angular_smooth (h : Seed Φ) (z : t<0) (x : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (angularPoint Φ)) (t,x) ∧
    ContDiffAt ℝ ∞ (Function.uncurry (angularStress Φ)) (t,x) ∧
    ContDiffAt ℝ ∞ (Function.uncurry (ratio Φ)) (t,x) := by
  have w : t ∈ Ioo (t-1) (t/2) := ⟨by linarith,by linarith⟩
  have v := levels (a:=t-1) (b:=t/2) h (by linarith)
  exact ⟨Rows.finish (fun j => (v j).pt) w x,Rows.finish (fun j => (v j).w) w x,
    Rows.finish (fun j => (v j).u) w x⟩

end

end OppositeHeat

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.OppositeHeat.product_rows
#print axioms MigrationGeometry.Carrier.OppositeHeat.conjugate_rows
#print axioms MigrationGeometry.Carrier.OppositeHeat.integrated_rows
#print axioms MigrationGeometry.Carrier.OppositeHeat.initial_level
#print axioms MigrationGeometry.Carrier.OppositeHeat.Level.slope
#print axioms MigrationGeometry.Carrier.OppositeHeat.Level.alpha
#print axioms MigrationGeometry.Carrier.OppositeHeat.Level.anchor
#print axioms MigrationGeometry.Carrier.OppositeHeat.Level.clock
#print axioms MigrationGeometry.Carrier.OppositeHeat.Level.speed
#print axioms MigrationGeometry.Carrier.OppositeHeat.Level.flux
#print axioms MigrationGeometry.Carrier.OppositeHeat.Level.motion
#print axioms MigrationGeometry.Carrier.OppositeHeat.Level.next
#print axioms MigrationGeometry.Carrier.OppositeHeat.levels
#print axioms MigrationGeometry.Carrier.OppositeHeat.angular_smooth
