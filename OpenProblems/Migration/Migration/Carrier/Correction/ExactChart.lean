import Migration.Carrier.Correction.ChartEquations

/-! # From the shifted correction equations to all identities of (2.1) at once -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Correction

section
open SlowHeat SlowHeat.Parameters EvenHeat EvenHeat.Background
variable {t q : ℝ}
namespace Solves
variable {A : Setup} {v : Path} (h : Solves A v)
include h

theorem offset (b : t≤0) (q : ℝ) :
    (total A v).a t = (A.input t q).offset (v t q) := by
  rw [Site.offset,h.scalar t b]
  rfl

theorem ratio (b : t≤0) (q : ℝ) :
    (total A v).b t q-(total A v).a t = sin q * (total A v).r t q := by
  rw [h.offset b q]
  exact (A.input t q).balance (v t q) (h.quotient t b q) (A.divisible _ _)

theorem trace (b : t≤0) : (total A v).a t = (total A v).b t 0 := by
  symm
  simpa [sub_eq_zero] using h.ratio b 0

theorem y_q (b : t≤0) (q : ℝ) :
    HasDerivAt ((total A v).y t) ((total A v).z t q) q :=
  ((A.y_q t q).add (A.w_q t q)).add ((h.slope t b q).const_mul (scale t))

theorem z_q (b : t≤0) (q : ℝ) :
    HasDerivAt ((total A v).z t) ((total A v).zq t q) q :=
  ((A.z_q t q).add (A.L_q t q)).add ((h.bend t b q).const_mul (scale t))

theorem force (b : t≤0) (q : ℝ) :
    (total A v).force t q = (A.input t q).rhs (v t q) := by
  rw [Fields.force,h.offset b q]
  rfl

theorem y_t (b : t≤0) (q : ℝ) :
    let X := total A v
    HasDerivWithinAt (fun u => X.y u q) (X.force t q-X.zq t q-X.y t q) (Iic 0) t := by
  dsimp only
  rw [h.force b]
  have d := ((A.y_t b q).add (A.w_t b q).hasDerivWithinAt).add
    ((scale_t t).hasDerivWithinAt.mul (h.height t b q))
  apply d.congr_deriv
  have k := (A.input t q).height_identity (v t q) (A.trig t q) (A.eps t q).ne' (h.quotient t b q)
  rw [←k]
  change _ = _ - (A.input t q).bend (v t q) - (A.input t q).height (v t q)
  rw [show scale t = (A.input t q).ε from rfl,Site.bend,Site.height]
  unfold Setup.yRate
  ring

end Solves

end

/-! ## Return to the closed-past strain and mass laws using one physical flux -/

section
open SlowHeat SlowHeat.Parameters EvenHeat EvenHeat.Background
variable {t q : ℝ}
namespace Solves
variable {A : Setup} {v : Path} (h : Solves A v)
include h

theorem f_eq (b : t≤0) :
    (total A v).f t = (fun y => sin y^2 * (A.input t y).b) +
      fun y => scale t * (sin y^2*((v t y).B-(v t y).A)) := by
  funext y
  rw [Fields.f,h.offset b y,Pi.add_apply]
  change sin y^2*((A.input t y).strain (v t y)-_) = _
  rw [Site.strain,Site.offset,show scale t = (A.input t y).ε from rfl]
  ring

theorem f_q (b : t≤0) (q : ℝ) :
    let X := total A v
    HasDerivAt (X.f t) (sin q^2 / X.m t q * X.I t q) q := by
  dsimp only
  rw [h.f_eq b]
  apply ((A.current b q).add ((h.middle t b q).const_mul (scale t))).congr_deriv
  exact (A.input t q).middle_identity (v t q) (A.mass_pos t q).ne' (A.eps t q).ne'

theorem I_q (b : t≤0) (q : ℝ) :
    HasDerivAt ((total A v).I t) (deriv (fun y => (A.input t y).I) q +
      scale t * deriv (fun y => (v t y).U) q) q :=
  (A.I_q b q).add ((h.current t b q).hasDerivAt.const_mul (scale t))

omit h in
theorem m_eq (A : Setup) (v : Path) (t q : ℝ) :
    (total A v).m t q =
      (A.input t q).premass + (A.input t q).P + A.limiting^2 * cos q^2 +
        scale t * shiftedMass A v t q :=
  (A.input t q).mass_identity (v t q) (A.eps t q).ne'

theorem m_t (b : t≤0) (q : ℝ) :
    HasDerivWithinAt (fun u => (total A v).m u q) (deriv ((total A v).I t) q) (Iic 0) t := by
  simp only [m_eq,(h.I_q b q).deriv]
  apply (((A.mass_t b q).add_const (A.limiting^2 * cos q^2)).add
    ((scale_t t).hasDerivWithinAt.mul (h.mass t b q))).congr_deriv
  ring

theorem exact_chart : (total A v).Laws :=
  ⟨fun _ => h.trace, fun _ => h.ratio, fun _ => h.y_q, fun _ => h.z_q,
    fun _ => h.y_t, fun _ => h.f_q, fun _ b q => (h.I_q b q).differentiableAt,
    fun _ => h.m_t⟩

end Solves

end

end Correction

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Correction.Solves.trace
#print axioms MigrationGeometry.Carrier.Correction.Solves.y_t
#print axioms MigrationGeometry.Carrier.Correction.Solves.m_eq
#print axioms MigrationGeometry.Carrier.Correction.Solves.exact_chart
