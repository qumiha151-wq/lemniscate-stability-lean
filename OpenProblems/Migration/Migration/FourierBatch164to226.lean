import Migration.FourierCertifiedSource
import Migration.RiccatiRoundingCertificate
import Migration.FourierSource164Bounds
import Migration.FourierSource165Bounds
import Migration.FourierSource166Bounds
import Migration.FourierSource167Bounds
import Migration.FourierSource168Bounds
import Migration.FourierSource169Bounds
import Migration.FourierBatch170to226

namespace MigrationGeometry.NormalJacobi.Rounding.Input.SourceBatch164to226

open Source164 in
def source164 : CertifiedSource where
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

open Source165 in
def source165 : CertifiedSource where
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

open Source166 in
def source166 : CertifiedSource where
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

open Source167 in
def source167 : CertifiedSource where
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

open Source168 in
def source168 : CertifiedSource where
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

open Source169 in
def source169 : CertifiedSource where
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

def sources : List CertifiedSource := [source164, source165, source166, source167, source168, source169] ++ SourceBatch170to226.sources

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table_segment : sources.map CertifiedSource.row = (allRows.drop 118).take 63 := by
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem indices : sources.map (·.row.source)=List.range' 164 63 := by
  decide +kernel

end MigrationGeometry.NormalJacobi.Rounding.Input.SourceBatch164to226
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.SourceBatch164to226.table_segment
