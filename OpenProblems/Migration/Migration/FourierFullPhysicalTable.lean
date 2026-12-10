import Migration.FourierPhysicalTable
import Migration.FourierMatrixChecker

namespace MigrationGeometry.NormalJacobi.Rounding
open Input Input.CrossRaw
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def fullRowCaps (r : Row) : Bool := decide
  (r.v.center+r.v.error≤6*r.denominator ∧ r.w.center+r.w.error≤5*r.denominator ∧
   r.j.center+r.j.error≤7*r.denominator ∧
   topCap r*F^4<offset 185*r.denominator^4 ∧
   lowCap r*F^4<offset 185*F^2*r.denominator^4 ∧
   crossCap r*F^4<offset 185*(40*F^2)*r.denominator^4)

theorem full_caps_checked : allRows.all fullRowCaps=true := by decide +kernel

def fullHalfCaps : Option MixedCertificate.Charges → Bool
  | none => true
  | some q => decide (5490156262≤q.tube ∧ q.total≤22295452958)

theorem full_half_checked : MixedCertificate.rows.all fullHalfCaps=true := by decide +kernel

theorem bounds_at_half (n : ℕ) (q : MixedCertificate.Charges)
    (hn : MixedCertificate.rows[n]?=some (some q)) :
    5490156262≤q.tube ∧ q.total≤22295452958 := by
  have mem:=List.mem_of_getElem? hn
  exact of_decide_eq_true (List.all_eq_true.mp full_half_checked (some q) mem)

theorem all_active_gaps (n : ℕ) (q : MixedCertificate.Charges)
    (hn : MixedCertificate.rows[n]?=some (some q)) :
    (2704547042:ℝ)/10^12 ≤ 1/40-(q.total:ℝ)/MixedCertificate.scale := by
  have h : (q.total:ℝ)≤22295452958 := by exact_mod_cast (bounds_at_half n q hn).2
  norm_num [MixedCertificate.scale]
  linarith only [h]

end MigrationGeometry.NormalJacobi.Rounding
#print axioms MigrationGeometry.NormalJacobi.Rounding.all_active_gaps
