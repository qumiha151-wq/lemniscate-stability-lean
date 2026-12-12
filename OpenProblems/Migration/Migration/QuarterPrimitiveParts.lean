import Migration.QuarterPhysicalResidual

/-! Integration by parts inside the Fourier primitive. The constant mode
is removed by a contraction on the path Wiener space. -/

noncomputable section
open Set
namespace MigrationGeometry.RestartDuhamel.PrimitiveBounds
open _root_.MigrationGeometry.RestartDuhamel.Field PhysicalModes
variable {h : ℝ}
set_option maxHeartbeats 900000

theorem ext_field {p q : Spectrum h}
    (same : ∀ t s, field p t s = field q t s) : p=q := by
  apply Subtype.ext
  funext n
  apply ContinuousMap.ext
  intro t
  exact (coeff_field p t n).symm.trans ((congrArg (fun f => coeff f n)
    (funext (same t))).trans (coeff_field q t n))

theorem field_sub (p q : Spectrum h) (t : Icc (0:ℝ) h) (s : ℝ) :
    field (p-q) t s = field p t s - field q t s := by
  rw [field,field,field,←(term_summable _ t s).of_norm.tsum_sub
    (term_summable _ t s).of_norm]
  apply tsum_congr
  intro n
  exact sub_mul .. 

theorem prim_add (p q : Spectrum h) :
    primitive (p+q) = primitive p + primitive q := by
  apply Subtype.ext
  funext n
  exact smul_add (primitiveSymbol n) (p n) (q n)

theorem prim_sub (p q : Spectrum h) :
    primitive (p-q) = primitive p - primitive q := by
  apply Subtype.ext
  funext n
  exact smul_sub (primitiveSymbol n) (p n) (q n)

theorem prim_scale (r : ℝ) (p : Spectrum h) :
    primitive (r • p) = r • primitive p := by
  apply Subtype.ext
  funext n
  exact smul_comm (primitiveSymbol n) r (p n)

theorem tangent_sub (p q : Spectrum h) :
    tangentRate (p-q) = tangentRate p - tangentRate q := by
  apply Subtype.ext
  funext n
  exact smul_sub (firstSymbol n) (p n) (q n)

theorem second_sub (p q : Spectrum h) :
    secondRate (p-q) = secondRate p - secondRate q := by
  apply Subtype.ext
  funext n
  exact smul_sub (secondSymbol n) (p n) (q n)

def Diff (p q : Spectrum h) : Prop :=
  ∀ t s, HasDerivAt (field p t) (field q t s) s

theorem angle_diff (p : Spectrum h) : Diff (angleSpectrum p) (tangentRate p) := by
  intro t s
  rw [show field (angleSpectrum p) t = AngularReality.reconstructedAngle p t from
    funext (angle_field p t)]
  exact first_angle_deriv .. 

theorem tangent_diff (p : Spectrum h) : Diff (tangentRate p) (secondRate p) :=
  second_angle_deriv p

theorem Diff.prod_rule {p q r s : Spectrum h} (dp : Diff p q) (dr : Diff r s) :
    Diff (product p r) (product q r+product p s) := by
  intro t x
  rw [show field (product p r) t = (field p t)*(field r t) from funext (field_product p r t),
    field_add,field_product,field_product]
  exact (dp t x).mul (dr t x)

theorem cube_diff {p q : Spectrum h} (dp : Diff p q) :
    Diff (product (product p p) p) ((3:ℝ) • product (product p p) q) := by
  have d := (dp.prod_rule dp).prod_rule dp
  have eqn : product (product q p+product p q) p + product (product p p) q =
      (3:ℝ) • product (product p p) q := by
    apply ext_field
    intro t x
    simp only [field_add,field_product,field_real_smul]
    push_cast
    ring
  rw [eqn] at d
  exact d

theorem Diff.removeMean {p q : Spectrum h} (dp : Diff p q) :
    ‖primitive q‖ ≤ ‖p‖ := by
  apply lp.norm_mono (by norm_num : (1:ENNReal) ≠ 0)
  intro n
  by_cases e : n=0
  · subst n
    have z : primitive q 0=0 := ContinuousMap.ext (primitive_zero q)
    rw [z,norm_zero]
    exact norm_nonneg _
  have cap : primitive q n = p n := by
    apply ContinuousMap.ext
    intro t
    have edge : field p t Field.period = field p t 0 := by
      simpa only [zero_add] using field_periodic p t 0
    have con : Continuous (field q t) :=
      (field_joint_continuous q).comp (continuous_const.prodMk continuous_id)
    have coef : q n t = Complex.I*(n:ℂ)*p n t := by
      have a := coeff_space n edge (dp t) con
      change fourierCoeffOn Field.period_pos (field q t) n =
        Complex.I*(n:ℂ)*fourierCoeffOn Field.period_pos (field p t) n at a
      rwa [coeff_field,coeff_field] at a
    change primitiveSymbol n * q n t = _
    rw [coef]
    have nz : (n:ℂ)≠0 := by exact_mod_cast e
    unfold primitiveSymbol
    push_cast
    field_simp [nz]
    linear_combination -p n t * Complex.I_sq
  rw [cap]

theorem parts {p q r s : Spectrum h} (dp : Diff p q) (dr : Diff r s) :
    ‖primitive (product p s)‖ ≤ ‖p‖*‖r‖ + ‖primitive (product q r)‖ := by
  have cap := (dp.prod_rule dr).removeMean
  rw [prim_add] at cap
  have eqn : primitive (product p s) =
      primitive (product q r)+primitive (product p s)-primitive (product q r) := by abel
  conv_lhs => rw [eqn]
  exact (norm_sub_le ..).trans
    (add_le_add (cap.trans (product_norm ..)) le_rfl)

end MigrationGeometry.RestartDuhamel.PrimitiveBounds
#print axioms MigrationGeometry.RestartDuhamel.PrimitiveBounds.parts
#print axioms MigrationGeometry.RestartDuhamel.PrimitiveBounds.cube_diff
