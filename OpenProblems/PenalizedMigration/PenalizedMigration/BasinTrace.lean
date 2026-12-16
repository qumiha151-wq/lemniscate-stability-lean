import PenalizedMigration.ChargeEquations

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge.Basin
open PhysicalModes AngularReality AngleRecovery Parametric GeometricRate
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

/-! Uniform sampling of a rough slab. The spectrum stores two derivatives.
No regularity or equation is required for the parameter space. -/

variable {h : ℝ} {X : Type} [TopologicalSpace X]

theorem field_cont {a : X → Spectrum h} {t : X → Icc (0:ℝ) h} {s : X → ℝ}
    (ca : Continuous a) (ct : Continuous t) (cs : Continuous s) :
    Continuous (fun x => Field.field (a x) (t x) (s x)) := by
  rw [continuous_iff_continuousAt]
  intro b
  have zero : Tendsto (fun x => Field.field (a x - a b) (t x) (s x)) (𝓝 b) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (g:=fun x => ‖a x-a b‖) ?_
      (tendsto_iff_norm_sub_tendsto_zero.mp (ca.tendsto b))
    intro x
    rw [Field.field,←abs_total (a x-a b)]
    exact (norm_tsum_le_tsum_norm (Field.term_summable _ _ _)).trans
      ((Field.term_summable _ _ _).tsum_le_tsum (Field.term_le _ _ _) (abs_summable _))
  have atb := ((Field.field_joint_continuous (a b)).comp (ct.prodMk cs)).tendsto b
  have q := zero.add atb
  simp only [Function.comp_apply,←Field.field_add,sub_add_cancel,zero_add] at q
  exact q

theorem act_cont {z : X → State h} {t : X → ℝ} (hh : 0<h)
    (cz : Continuous z) (ct : Continuous t) :
    Continuous (fun x => amount hh (z x) (t x)) := by
  have c : Continuous (fun p : Spectrum h => p 0) := by
    apply LipschitzWith.continuous (K:=1)
    intro p q
    simp only [ENNReal.coe_one,one_mul]
    rw [edist_dist,edist_dist,dist_eq_norm,dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (lp.norm_apply_le_norm one_ne_zero (p-q) 0)
  exact Complex.continuous_re.comp
    (continuous_eval.comp ((c.comp cz.snd).prodMk ((show Continuous (projIcc (0:ℝ) h hh.le) from continuous_projIcc).comp ct)))

theorem multiplier_cont {a : X → Spectrum h} (ca : Continuous a)
    {w : ℤ → ℂ} {b : ∀ n, ‖w n‖≤1} :
    Continuous (fun x => multiplier w b (a x)) :=
  (multiplierCLM h w b).continuous.comp ca

variable {a : X → Spectrum h} {t s : X → ℝ}

theorem native_cont (hh : 0<h) (ca : Continuous a) (ct : Continuous t) (cs : Continuous s) :
    Continuous (fun x => nativePhase hh (a x) (t x) (s x)) := by
  have q : Continuous (fun x => Field.angleSpectrum (a x)) := multiplier_cont ca
  have r := field_cont q ((show Continuous (projIcc (0:ℝ) h hh.le) from continuous_projIcc).comp ct) cs
  simp only [Field.angle_field] at r
  exact Complex.continuous_re.comp r

theorem v_eq (hh : 0<h) (x : Spectrum h) (u : ℝ) :
    iteratedDeriv 1 (nativePhase hh x u) =
      fun y => (Field.field (Field.tangentRate x) (projIcc 0 h hh.le u) y).re := by
  rw [iteratedDeriv_one]
  funext y
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y
    (Field.first_angle_deriv x (projIcc 0 h hh.le u) y)).deriv

theorem w_eq (hh : 0<h) (x : Spectrum h) (u : ℝ) :
    iteratedDeriv 2 (nativePhase hh x u) =
      fun y => (Field.field (Field.secondRate x) (projIcc 0 h hh.le u) y).re := by
  rw [iteratedDeriv_succ,v_eq]
  funext y
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y
    (Field.second_angle_deriv x (projIcc 0 h hh.le u) y)).deriv

theorem v_cont (hh : 0<h) (ca : Continuous a) (ct : Continuous t) (cs : Continuous s) :
    Continuous (fun x => iteratedDeriv 1 (nativePhase hh (a x) (t x)) (s x)) := by
  have q : Continuous (fun x => Field.tangentRate (a x)) := multiplier_cont ca
  simp only [v_eq]
  exact Complex.continuous_re.comp (field_cont q ((show Continuous (projIcc (0:ℝ) h hh.le) from continuous_projIcc).comp ct) cs)

theorem w_cont (hh : 0<h) (ca : Continuous a) (ct : Continuous t) (cs : Continuous s) :
    Continuous (fun x => iteratedDeriv 2 (nativePhase hh (a x) (t x)) (s x)) := by
  have q : Continuous (fun x => Field.secondRate (a x)) := multiplier_cont ca
  simp only [w_eq]
  exact Complex.continuous_re.comp (field_cont q ((show Continuous (projIcc (0:ℝ) h hh.le) from continuous_projIcc).comp ct) cs)

end MigrationGeometry.RestartDuhamel.Charge.Basin
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.field_cont
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.act_cont
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.native_cont
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.v_cont
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.w_cont
