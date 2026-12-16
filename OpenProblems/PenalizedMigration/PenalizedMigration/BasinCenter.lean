import PenalizedMigration.BasinRead
import PenalizedMigration.BasinSweep
import PenalizedMigration.ChargeClosed

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.RestartDuhamel.Charge.Basin
open PhysicalModes AngularReality AngleRecovery Parametric GeometricRate
set_option maxHeartbeats 430000
set_option backward.isDefEq.respectTransparency false

variable {h : ℝ} {θ : ℝ → ℝ → ℝ}
  {A : ℝ → ℝ → ℝ → ℝ} {M : ℝ → ℝ → ℝ}

private theorem slice_aux (Y : ℝ → ℝ → ℝ → ℂ)
    (q : PlaneJets h 0 (fun z t => Y z.1 t z.2)) (a : ℝ) :
    ContinuousOn (Function.uncurry (Y a)) (Icc 0 h ×ˢ (univ : Set ℝ)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let S := Icc 0 h ×ˢ (univ : Set ℝ)
  have k : Continuous (fun z : S => ((a,z.val.2),(⟨z.val.1,z.property.1⟩ : Icc (0:ℝ) h))) :=
    (continuous_const.prodMk (continuous_snd.comp continuous_subtype_val)).prodMk
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
  exact q.continuous.comp k

variable (p : Deformation h θ A M)
include p

omit p in
private theorem one_space {F : ℝ → ℝ → ℂ}
    (c : ContinuousOn (Function.uncurry F) (Icc 0 h ×ˢ (univ:Set ℝ)))
    {u : ℝ} (hu : u ∈ Icc 0 h) : Continuous (F u) :=
  c.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hu,mem_univ _⟩)

theorem motion_space (a : ℝ) {u : ℝ} (hu : u ∈ Icc 0 h) :
    Continuous (motion (A a u) (M a u)) :=
  one_space (F:=fun s x => motion (A a s) (M a s) x)
    (slice_aux (fun v s x => motion (A v s) (M v s) x)
      (motion_jets (p.jets 0).1 (p.jets 0).2) a) hu

theorem scaled_motion (r a : ℝ) :
    ContinuousOn (Function.uncurry (fun s x =>
      (scaleR r (A a) (M a) s:ℂ)*motion (A a s) (M a s) x))
      (Icc 0 h ×ˢ (univ : Set ℝ)) :=
  slice_aux (fun u s x => (scaleR r (A u) (M u) s:ℂ)*motion (A u s) (M u s) x)
    ((motion_jets (p.jets 0).1 (p.jets 0).2).scale (p.radius 0 r)) a

omit p in
theorem spatial_integral {f : ℝ → ℝ} (sm : ContDiff ℝ ∞ f) (per : Function.Periodic f period)
    (m : ℝ) (c : Continuous (motion f m)) (z : ℂ) :
    z * (∫ x in (0:ℝ)..period, bulk f m x) = ∫ x in (0:ℝ)..period, z * motion f m x := by
  have j := balance sm per m (c.intervalIntegrable ..) ((bulk_cont sm m).intervalIntegrable ..)
  rw [intervalIntegral.integral_const_mul,j]

theorem impulse_original (r a : ℝ) {t : ℝ} (ht : t ∈ Icc 0 h) :
    impulse r (A a) (M a) t = ∫ u in (0:ℝ)..t, ∫ x in (0:ℝ)..period,
      (scaleR r (A a) (M a) u:ℂ)*motion (A a u) (M a u) x := by
  unfold impulse
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le ht.1] at hu
  exact spatial_integral (p.smooth a u) (p.periodic a u) (M a u)
    (motion_space p a ⟨hu.1,hu.2.trans ht.2⟩) _

/-- The centroid displacement, multiplied by the period. No hypothesis
about the final position, convexity or embeddedness enters this identity. -/
theorem displacement (b : ℂ) (r a : ℝ) {t : ℝ} (ht : t ∈ Icc 0 h) :
    impulse r (A a) (M a) t =
    (∫ x in (0:ℝ)..period, plane b r (A a) (M a) t x) -
    (∫ x in (0:ℝ)..period, plane b r (A a) (M a) 0 x) := by
  have sub : Icc (0:ℝ) t ×ˢ (univ:Set ℝ) ⊆ Icc 0 h ×ˢ (univ:Set ℝ) :=
    fun _ g => ⟨⟨g.1.1,g.1.2.trans ht.2⟩,g.2⟩
  exact (impulse_original p r a ht).trans (sweep ht.1 ((position_cont p b r a).mono sub)
    ((scaled_motion p r a).mono sub)
    (fun u hu x => plane_rate p b r a (t:=u) ⟨hu.1,hu.2.trans_le ht.2⟩ x))

theorem reconstruct (b : ℂ) (r a : ℝ) {t : ℝ} (ht : t ∈ Icc 0 h) :
    display b r (A a) (M a) t = plane b r (A a) (M a) t := by
  let R := arm r (A a) (M a)
  let B := track b r (A a) (M a)
  have c (u : ℝ) : Continuous (R u) := by
    have e : Continuous (fun x => (scaleR r (A a) (M a) u:ℂ)*direction (A a u x)) :=
      continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (p.smooth a u).continuous).mul continuous_const))
    exact continuous_iff_continuousAt.mpr fun x =>
      (e.integral_hasStrictDerivAt 0 x).hasDerivAt.continuousAt
  have eq (u : ℝ) : (∫ x in (0:ℝ)..period, plane b r (A a) (M a) u x) =
      (period:ℂ)*B u + ∫ x in (0:ℝ)..period, R u x := mean_shift (B u) (c u)
  have e : B 0 = b := by simp only [B,track,intervalIntegral.integral_same,add_zero]
  have ne : (period:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr period_pos.ne'
  funext x
  unfold display
  rw [displacement p b r a ht,eq,eq,e]
  change b + ((∫ y in (0:ℝ)..period, R 0 y) +
    ((period:ℂ)*B t + (∫ y in (0:ℝ)..period, R t y) -
      ((period:ℂ)*b + (∫ y in (0:ℝ)..period, R 0 y))) -
      (∫ y in (0:ℝ)..period, R t y)) / (period:ℂ) + R t x = B t + R t x
  field_simp
  ring

end MigrationGeometry.RestartDuhamel.Charge.Basin
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.displacement
#print axioms MigrationGeometry.RestartDuhamel.Charge.Basin.reconstruct
