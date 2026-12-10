import Migration.FourierCertifiedSource
import Migration.RiccatiRoundingCertificate
import Migration.FourierSource170Bounds
import Migration.FourierSource171Bounds
import Migration.FourierSource172Bounds
import Migration.FourierSource173Bounds
import Migration.FourierSource174Bounds
import Migration.FourierSource175Bounds
import Migration.FourierBatch176to226

namespace MigrationGeometry.NormalJacobi.Rounding.Input.SourceBatch170to226

open Source170 in
def source170 : CertifiedSource where
  arrays := ⟨angle,witnessC,witnessB,witnessA,vSpec.rootNum,vSpec.rootDen,vSpec.sourceDen,cSpec.sourceDen⟩
  row := certifiedRow
  row_passes := row_passes
  valid := by
    intro k
    cases k with
    | v => exact v_fits
    | w => exact w_fits
    | j => exact j_fits
    | c => exact c_fits
    | b => exact b_fits
    | a => exact a_fits
    | dc => exact dc_fits
    | db => exact db_fits
    | da => exact da_fits

open Source171 in
def source171 : CertifiedSource where
  arrays := ⟨angle,witnessC,witnessB,witnessA,vSpec.rootNum,vSpec.rootDen,vSpec.sourceDen,cSpec.sourceDen⟩
  row := certifiedRow
  row_passes := row_passes
  valid := by
    intro k
    cases k with
    | v => exact v_fits
    | w => exact w_fits
    | j => exact j_fits
    | c => exact c_fits
    | b => exact b_fits
    | a => exact a_fits
    | dc => exact dc_fits
    | db => exact db_fits
    | da => exact da_fits

open Source172 in
def source172 : CertifiedSource where
  arrays := ⟨angle,witnessC,witnessB,witnessA,vSpec.rootNum,vSpec.rootDen,vSpec.sourceDen,cSpec.sourceDen⟩
  row := certifiedRow
  row_passes := row_passes
  valid := by
    intro k
    cases k with
    | v => exact v_fits
    | w => exact w_fits
    | j => exact j_fits
    | c => exact c_fits
    | b => exact b_fits
    | a => exact a_fits
    | dc => exact dc_fits
    | db => exact db_fits
    | da => exact da_fits

open Source173 in
def source173 : CertifiedSource where
  arrays := ⟨angle,witnessC,witnessB,witnessA,vSpec.rootNum,vSpec.rootDen,vSpec.sourceDen,cSpec.sourceDen⟩
  row := certifiedRow
  row_passes := row_passes
  valid := by
    intro k
    cases k with
    | v => exact v_fits
    | w => exact w_fits
    | j => exact j_fits
    | c => exact c_fits
    | b => exact b_fits
    | a => exact a_fits
    | dc => exact dc_fits
    | db => exact db_fits
    | da => exact da_fits

open Source174 in
def source174 : CertifiedSource where
  arrays := ⟨angle,witnessC,witnessB,witnessA,vSpec.rootNum,vSpec.rootDen,vSpec.sourceDen,cSpec.sourceDen⟩
  row := certifiedRow
  row_passes := row_passes
  valid := by
    intro k
    cases k with
    | v => exact v_fits
    | w => exact w_fits
    | j => exact j_fits
    | c => exact c_fits
    | b => exact b_fits
    | a => exact a_fits
    | dc => exact dc_fits
    | db => exact db_fits
    | da => exact da_fits

open Source175 in
def source175 : CertifiedSource where
  arrays := ⟨angle,witnessC,witnessB,witnessA,vSpec.rootNum,vSpec.rootDen,vSpec.sourceDen,cSpec.sourceDen⟩
  row := certifiedRow
  row_passes := row_passes
  valid := by
    intro k
    cases k with
    | v => exact v_fits
    | w => exact w_fits
    | j => exact j_fits
    | c => exact c_fits
    | b => exact b_fits
    | a => exact a_fits
    | dc => exact dc_fits
    | db => exact db_fits
    | da => exact da_fits

def sources : List CertifiedSource := [source170, source171, source172, source173, source174, source175] ++ SourceBatch176to226.sources

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table_segment : sources.map CertifiedSource.row = (allRows.drop 124).take 57 := by
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem indices : sources.map (·.row.source)=List.range' 170 57 := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.SourceBatch170to226
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.SourceBatch170to226.table_segment
