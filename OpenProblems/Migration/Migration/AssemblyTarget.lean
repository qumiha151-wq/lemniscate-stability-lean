import Migration.AssemblyBoundary
import Migration.RowEnergyFinal

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Assembly
open PhysicalModes GeometricRate Flow ProjectedAngle
open ExactInitial.Packed SpectralCap Bigraded
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open ExactInitial.Packed.Support

/-- Subtract a short list of positive frequencies. The coefficients
past its end have to agree exactly. -/
def subtract : List Support.Row → List Support.Row → List Support.Row → Bool
  | [],l,r => decide (l=r)
  | c::cs,a::l,b::r => decide (a.1=c.1 ∧ b.1=c.1 ∧ a.2.1=b.2.1+c.2.1 ∧
      a.2.2=b.2.2+c.2.2) && subtract cs l r
  | _::_,_,_ => false

def synth (l : List Support.Row) (x : ℝ) := (l.map (fun r => signalRow r x)).sum

theorem difference {c l r : List Support.Row} (h : subtract c l r = true) (x : ℝ) :
    synth l x = synth r x + synth c x := by
  induction c generalizing l r with
  | nil =>
    simp only [subtract,decide_eq_true_eq] at h
    simp [h,synth]
  | cons z zs ih =>
    cases l with
    | nil => simp [subtract] at h
    | cons a l =>
      cases r with
      | nil => simp [subtract] at h
      | cons b r =>
        simp only [subtract,Bool.and_eq_true,decide_eq_true_eq] at h
        have e : signalRow a x = signalRow b x + signalRow z x := by
          simp only [signalRow,h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2,Int.cast_add]
          ring
        have add (y : Support.Row) (ys : List Support.Row) :
            synth (y::ys) x = signalRow y x + synth ys x := by simp [synth]
        rw [add,add,add,e,ih h.2]
        ring

def near (t q : Table) :=
  subtract (Target.data.map rowOf) (t.rows 1) (q.rows 1) &&
    Mass.ordered q && decide (2*q.energy*800^2 ≤ unit^2)

theorem relative {t q : Table} (h : near t q = true) (x : ℝ) :
    realPart t x/unit - Target.wave x = realPart q x/unit := by
  have d := difference ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1) x
  change t.signal 1 x = q.signal 1 x + _ at d
  rw [SpectralCap.realPart,d,Complex.add_re,mul_add,add_div,Target.wave,
    ←SpectralCap.rest,SpectralCap.realPart]
  exact add_sub_cancel_right _ _

theorem near_energy {t q : Table} (h : near t q = true) :
    (∫ x in (0:ℝ)..period, (realPart t x/unit-Target.wave x)^2) ≤ period*(1/800)^2 := by
  simp_rw [relative h,div_pow]
  simp only [near,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [intervalIntegral.integral_div,Mass.parseval _ h.1.2,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ period_pos.le
  have e : 2*(q.energy:ℝ)*800^2 ≤ (unit:ℝ)^2 := by exact_mod_cast h.2
  rw [one_pow,div_le_div_iff₀ (pow_pos unit_pos _) (by norm_num),one_mul]
  exact e

end MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Assembly
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Assembly.difference
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Assembly.relative
#print axioms MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest.Assembly.near_energy
