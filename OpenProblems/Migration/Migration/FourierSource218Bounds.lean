import Migration.FourierRawFields
import Migration.RiccatiRoundingRows08
import Migration.FourierSource218Angle
import Migration.FourierSource218WitnessC
import Migration.FourierSource218WitnessB
import Migration.FourierSource218WitnessA

namespace MigrationGeometry.NormalJacobi.Rounding.Input.Source218

def certifiedRow : Row := sourceRows08[12]'(by decide)

set_option maxHeartbeats 0 in
theorem row_passes : certifiedRow.passes=true := by
  apply List.all_eq_true.mp passes08
  exact List.getElem_mem _

def vSpec : Spec := ⟨1,39159,4096,144115188075855872,4398046511104⟩
noncomputable def vField := rawField vSpec angle

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v_fits : fits vSpec angle certifiedRow.denominator certifiedRow.v=true := by
  decide +kernel

theorem v_agrees (t x : ℝ) : agrees certifiedRow.denominator certifiedRow.v (vField t x) :=
  agrees_of_fits _ _ _ _ v_fits t x

def wSpec : Spec := ⟨2,39159,4096,144115188075855872,4398046511104⟩
noncomputable def wField := rawField wSpec angle

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem w_fits : fits wSpec angle certifiedRow.denominator certifiedRow.w=true := by
  decide +kernel

theorem w_agrees (t x : ℝ) : agrees certifiedRow.denominator certifiedRow.w (wField t x) :=
  agrees_of_fits _ _ _ _ w_fits t x

def jSpec : Spec := ⟨3,39159,4096,144115188075855872,4398046511104⟩
noncomputable def jField := rawField jSpec angle

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem j_fits : fits jSpec angle certifiedRow.denominator certifiedRow.j=true := by
  decide +kernel

theorem j_agrees (t x : ℝ) : agrees certifiedRow.denominator certifiedRow.j (jField t x) :=
  agrees_of_fits _ _ _ _ j_fits t x

def cSpec : Spec := ⟨0,39159,4096,4398046511104,4398046511104⟩
noncomputable def cField := rawField cSpec witnessC

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c_fits : fits cSpec witnessC certifiedRow.denominator certifiedRow.c=true := by
  decide +kernel

theorem c_agrees (t x : ℝ) : agrees certifiedRow.denominator certifiedRow.c (cField t x) :=
  agrees_of_fits _ _ _ _ c_fits t x

def bSpec : Spec := ⟨0,39159,4096,4398046511104,4398046511104⟩
noncomputable def bField := rawField bSpec witnessB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b_fits : fits bSpec witnessB certifiedRow.denominator certifiedRow.b=true := by
  decide +kernel

theorem b_agrees (t x : ℝ) : agrees certifiedRow.denominator certifiedRow.b (bField t x) :=
  agrees_of_fits _ _ _ _ b_fits t x

def aSpec : Spec := ⟨0,39159,4096,4398046511104,4398046511104⟩
noncomputable def aField := rawField aSpec witnessA

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem a_fits : fits aSpec witnessA certifiedRow.denominator certifiedRow.a=true := by
  decide +kernel

theorem a_agrees (t x : ℝ) : agrees certifiedRow.denominator certifiedRow.a (aField t x) :=
  agrees_of_fits _ _ _ _ a_fits t x

def dcSpec : Spec := ⟨1,39159,4096,4398046511104,4398046511104⟩
noncomputable def dcField := rawField dcSpec witnessC

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dc_fits : fits dcSpec witnessC certifiedRow.denominator certifiedRow.dc=true := by
  decide +kernel

theorem dc_agrees (t x : ℝ) : agrees certifiedRow.denominator certifiedRow.dc (dcField t x) :=
  agrees_of_fits _ _ _ _ dc_fits t x

def dbSpec : Spec := ⟨1,39159,4096,4398046511104,4398046511104⟩
noncomputable def dbField := rawField dbSpec witnessB

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem db_fits : fits dbSpec witnessB certifiedRow.denominator certifiedRow.db=true := by
  decide +kernel

theorem db_agrees (t x : ℝ) : agrees certifiedRow.denominator certifiedRow.db (dbField t x) :=
  agrees_of_fits _ _ _ _ db_fits t x

def daSpec : Spec := ⟨1,39159,4096,4398046511104,4398046511104⟩
noncomputable def daField := rawField daSpec witnessA

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem da_fits : fits daSpec witnessA certifiedRow.denominator certifiedRow.da=true := by
  decide +kernel

theorem da_agrees (t x : ℝ) : agrees certifiedRow.denominator certifiedRow.da (daField t x) :=
  agrees_of_fits _ _ _ _ da_fits t x

theorem raw_matrix_margin (t x : ℝ)
    (h₀ : |riccati00 (vField t x).center (wField t x).center (jField t x).center (dcField t x).center (bField t x).center-1/40| ≤ (certifiedRow.norm0:ℝ)/(40*(F:ℝ)^4))
    (h₁ : |riccati11 (vField t x).center (daField t x).center (bField t x).center (aField t x).center-1/40| ≤ (certifiedRow.norm1:ℝ)/(40*(F:ℝ)^4))
    (hX : |riccati01 (dbField t x).center (cField t x).center (bField t x).center (aField t x).center| ≤ (certifiedRow.normX:ℝ)/(40*(F:ℝ)^4)) :
    1/40-(certifiedRow.charge:ℝ)/MixedCertificate.scale+|riccati01 (dbField t x).actual (cField t x).actual (bField t x).actual (aField t x).actual| ≤ riccati00 (vField t x).actual (wField t x).actual (jField t x).actual (dcField t x).actual (bField t x).actual ∧
    1/40-(certifiedRow.charge:ℝ)/MixedCertificate.scale+|riccati01 (dbField t x).actual (cField t x).actual (bField t x).actual (aField t x).actual| ≤ riccati11 (vField t x).actual (daField t x).actual (bField t x).actual (aField t x).actual :=
  matrix_margin certifiedRow row_passes _ _ _ _ _ _ _ _ _
    (v_agrees t x) (w_agrees t x) (j_agrees t x) (c_agrees t x) (b_agrees t x) (a_agrees t x) (dc_agrees t x) (db_agrees t x) (da_agrees t x) h₀ h₁ hX

end MigrationGeometry.NormalJacobi.Rounding.Input.Source218
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Source218.raw_matrix_margin
