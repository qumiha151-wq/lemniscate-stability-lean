import Migration.Carrier.Frequency.BoundedProjection

/-! # The fixed space and the kernel of the periodic projection in physical variables -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Frequency
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {k : ℕ} {f : ℝ → ℂ}

theorem centered_fixed : Centered f → removeC f = f := by
  rintro ⟨a,b⟩
  funext x
  apply Complex.ext
  · exact congrFun (remove_fix a) x
  · exact congrFun (remove_fix b) x

theorem project0_fixed (B : JacobiBasis 0) (c : Continuous f) (q : Cyclic f) :
    project0 B (cf 0 f) = cf 0 f ↔ Centered f := by
  rw [project0_cf B q c]
  constructor
  · intro h
    have e := unique_cf (cyclic_zero.mpr (removeC_cyclic q)) (removeC_cont c)
      (cyclic_zero.mpr q) c (congrFun h)
    rw [← e]
    exact removeC_centered c
  · intro h
    rw [centered_fixed h]

theorem removeC_kernel (c : Continuous f) : removeC f = 0 ↔ Translation f := by
  constructor
  · intro h
    obtain ⟨u,v,w,z,e⟩ := correction_translation f
    refine ⟨-u,-v,-w,-z,?_⟩
    funext x
    have p : f x + correction f x = 0 := congrFun h x
    rw [eq_neg_of_add_eq_zero_left p,e]
    apply Complex.ext <;> simp [pairC,translate] <;> ring
  · rintro ⟨u,v,w,z,rfl⟩
    have s (a b : ℝ) : remove (translate a b) = 0 := by
      funext x
      rw [remove,moment_translate ty_cont,moment_translate tx_cont,
        mass_tx,mass_ty,mass_cross,moment_comm tx ty,mass_cross]
      simp only [Pi.zero_apply,translate]
      field_simp
      ring
    funext x
    exact Complex.ext (congrFun (s u v) x) (congrFun (s w z) x)

theorem project0_kernel (B : JacobiBasis 0) (c : Continuous f) (q : Cyclic f) :
    project0 B (cf 0 f) = 0 ↔ Translation f := by
  rw [project0_cf B q c,← removeC_kernel c]
  have z : cf 0 0 = 0 := by funext n; simp [cf,avg]
  constructor
  · intro h
    exact unique_cf (cyclic_zero.mpr (removeC_cyclic q)) (removeC_cont c)
      (fun x => by simp) continuous_zero (congrFun (h.trans z.symm))
  · exact fun e => by rw [e,z]

end Frequency

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Frequency.project0_fixed
#print axioms MigrationGeometry.Carrier.Frequency.removeC_kernel
#print axioms MigrationGeometry.Carrier.Frequency.project0_kernel
