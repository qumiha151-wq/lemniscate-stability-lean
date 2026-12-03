import Migration.RiccatiRoundingTransfer
import Migration.RiccatiRoundingRows00
import Migration.RiccatiRoundingRows01
import Migration.RiccatiRoundingRows02
import Migration.RiccatiRoundingRows03
import Migration.RiccatiRoundingRows04
import Migration.RiccatiRoundingRows05
import Migration.RiccatiRoundingRows06
import Migration.RiccatiRoundingRows07
import Migration.RiccatiRoundingRows08
import Migration.RiccatiRoundingRows09

namespace MigrationGeometry.NormalJacobi.Rounding

def allRows : List Row := sourceRows00 ++ sourceRows01 ++ sourceRows02 ++ sourceRows03 ++ sourceRows04 ++ sourceRows05 ++ sourceRows06 ++ sourceRows07 ++ sourceRows08 ++ sourceRows09

theorem all_pass : allRows.all Row.passes=true := by
  simp only [allRows,List.all_append,passes00, passes01, passes02, passes03, passes04, passes05, passes06, passes07, passes08, passes09, Bool.and_self]

theorem passes_of_mem {r : Row} (h : r∈allRows) : r.passes=true :=
  List.all_eq_true.mp all_pass r h

/-- Correspondence to the two physical subintervals of each source slab,
including the six subintervals that use a curvature bound. -/
def matchesPhysicalRows (p : Row × ℕ) := p.1.source==p.2+46 &&
  [2*p.1.source,2*p.1.source+1].all (fun n => match MixedCertificate.rows[n]? with
    | some (some q) => q.ideal==p.1.charge
    | some none => MixedCertificate.universal n
    | none => false)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem physical_rows : allRows.length=181 ∧ allRows.zipIdx.all matchesPhysicalRows=true := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding
#print axioms MigrationGeometry.NormalJacobi.Rounding.all_pass
#print axioms MigrationGeometry.NormalJacobi.Rounding.physical_rows
