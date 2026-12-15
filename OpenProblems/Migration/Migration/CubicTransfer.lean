import Migration.CubicIdentity
import Migration.CubicArithmetic

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff
namespace MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
open MigrationGeometry.RestartDuhamel
open Flow PhysicalModes OneSided Quarter ExactInitial GeometricRate AngleRecovery
open AngleRecovery.Parametric AngularPiece LocalRate
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

namespace Archive.Book
open LabelRate

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {v n : Ticket} {i : ℕ}

def one (v : Ticket) := v.q/(unitDen:ℝ)
def total (v : Ticket) := v.w/(unitDen:ℝ)
def chord (v : Ticket) := v.o/(unitDen:ℝ)

theorem step_correct (h : stepTest (item i) v n = true) :
    (2+meshBill i)*(one v + total n) ≤ (2-meshBill i)*total v ∧
    (referenceRoot i)^2 * total v ≤ 1/10^6 := by
  unfold stepTest at h
  obtain ⟨e,t⟩ := of_decide_eq_true h
  rw [meshBill,step_duration,root_eq]
  constructor
  · apply step_real unit_pos time_pos k_pos
    exact_mod_cast e
  · have a : (10:ℝ)^6*((item i).k:ℝ)^2*(v.w:ℝ) ≤ (unitDen:ℝ)*(K:ℝ)^2 := by
      exact_mod_cast t
    have p := unit_pos
    have z := k_pos
    unfold total
    field_simp
    linarith only [a]

theorem weight_correct (h : weightTest (item i) (Twin.row i).E v n = true) :
    let b := toAccount v n
    0 < b.A ∧ (0 ≤ b.G ∧ b.G ≤ 1/10^18) ∧
    b.outgoing i ≤ chord v ∧ chord v ≤ (Twin.row i).E.baseRadius * b.G ∧
    (0 ≤ one v ∧ one v ≤ 5/4*Panel.load (453-i)) := by
  unfold weightTest at h
  obtain ⟨u,l,a,g,hi,lo,y⟩ := of_decide_eq_true h
  obtain ⟨cu,cl⟩ := radius_nums u l
  have p := unit_pos
  have pu : 0 < (upNum (Twin.row i).E:ℝ) := by exact_mod_cast u
  refine ⟨div_pos (by exact_mod_cast a) p,⟨div_nonneg (Nat.cast_nonneg _) p.le,?_⟩,
    ?_,?_,⟨div_nonneg (Nat.cast_nonneg _) p.le,?_⟩⟩
  · change (v.g:ℝ)/unitDen ≤ _
    rw [div_le_div_iff₀ p (by norm_num),mul_comm,one_mul]
    exact_mod_cast g
  · rw [Account.outgoing,cu]
    apply wt_real p pu
    exact_mod_cast hi
  · rw [cl]
    apply lower_real p d_pos
    exact_mod_cast lo
  · have e : (4:ℝ)*v.q ≤ 5*((item i).n:ℝ) := by exact_mod_cast y
    have eq : Panel.load (453-i) = ((item i).n:ℝ)/unitDen := by
      norm_num [Panel.load,item,unitDen]
    rw [eq,one]
    field_simp
    linarith only [e]

theorem fee_correct (h : weightTest (item i) (Twin.row i).E v n = true)
    (k : costTest (item i) (Twin.row i).E v = true) :
    cubicPayment (toAccount v n) (LabelRate.h (453-i)) (referenceRoot i) i ≤ (one v)^2 := by
  unfold weightTest at h
  obtain ⟨u,l,_⟩ := of_decide_eq_true h
  have pu : 0 < (upNum (Twin.row i).E:ℝ) := by exact_mod_cast u
  rw [cubicPayment,(radius_nums u l).1,step_duration,root_eq]
  unfold costTest at k
  apply cost_real unit_pos time_pos k_pos pu
  exact_mod_cast of_decide_eq_true k

end Archive.Book

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Book.step_correct
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Book.weight_correct
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Book.fee_correct
