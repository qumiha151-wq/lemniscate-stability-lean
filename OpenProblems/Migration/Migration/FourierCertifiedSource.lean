import Migration.FourierSourceDerivative

noncomputable section
namespace MigrationGeometry.NormalJacobi.Rounding.Input

inductive FieldIndex | v | w | j | c | b | a | dc | db | da
  deriving DecidableEq

def FieldIndex.bound : FieldIndex → Row → Bound
  | .v,r => r.v | .w,r => r.w | .j,r => r.j
  | .c,r => r.c | .b,r => r.b | .a,r => r.a
  | .dc,r => r.dc | .db,r => r.db | .da,r => r.da

structure SourceArrays where
  angle : List Raw
  witnessC : List Raw
  witnessB : List Raw
  witnessA : List Raw
  rootNum : ℕ
  rootDen : ℕ
  angleDen : ℕ
  witnessDen : ℕ

def SourceArrays.raw (s : SourceArrays) : FieldIndex → List Raw
  | .v | .w | .j => s.angle
  | .c | .dc => s.witnessC
  | .b | .db => s.witnessB
  | .a | .da => s.witnessA

def SourceArrays.spec (s : SourceArrays) (k : FieldIndex) : Spec :=
  let d:=match k with
    | .v | .dc | .db | .da => 1 | .w => 2 | .j => 3 | .c | .b | .a => 0
  let den:=match k with | .v | .w | .j => s.angleDen | _ => s.witnessDen
  ⟨d,s.rootNum,s.rootDen,den,4398046511104⟩

def SourceArrays.value (s : SourceArrays) (k : FieldIndex) (t x : ℝ) : Value :=
  rawField (s.spec k) (s.raw k) t x

/-- All four archived arrays, their denominators, and the nine individual
kernel computations are attached to one registered source row. -/
structure CertifiedSource where
  arrays : SourceArrays
  row : Row
  row_passes : row.passes=true
  valid : ∀k : FieldIndex, fits (arrays.spec k) (arrays.raw k) row.denominator (k.bound row)=true

theorem CertifiedSource.field_agrees (s : CertifiedSource) (k : FieldIndex) (t x : ℝ) :
    agrees s.row.denominator (k.bound s.row) (s.arrays.value k t x) :=
  agrees_of_fits _ _ _ _ (s.valid k) t x

theorem CertifiedSource.margin (s : CertifiedSource) (t x : ℝ)
    (h₀ : |riccati00 (s.arrays.value .v t x).center (s.arrays.value .w t x).center
       (s.arrays.value .j t x).center (s.arrays.value .dc t x).center (s.arrays.value .b t x).center-1/40|
        ≤(s.row.norm0:ℝ)/(40*(F:ℝ)^4))
    (h₁ : |riccati11 (s.arrays.value .v t x).center (s.arrays.value .da t x).center
       (s.arrays.value .b t x).center (s.arrays.value .a t x).center-1/40|≤(s.row.norm1:ℝ)/(40*(F:ℝ)^4))
    (hX : |riccati01 (s.arrays.value .db t x).center (s.arrays.value .c t x).center
       (s.arrays.value .b t x).center (s.arrays.value .a t x).center|≤(s.row.normX:ℝ)/(40*(F:ℝ)^4)) :
    let z:=fun k=>(s.arrays.value k t x).actual
    let lhs:=1/40-(s.row.charge:ℝ)/MixedCertificate.scale+|riccati01 (z .db) (z .c) (z .b) (z .a)|
    lhs≤riccati00 (z .v) (z .w) (z .j) (z .dc) (z .b) ∧ lhs≤riccati11 (z .v) (z .da) (z .b) (z .a) :=
  matrix_margin s.row s.row_passes _ _ _ _ _ _ _ _ _ (s.field_agrees .v t x)
    (s.field_agrees .w t x) (s.field_agrees .j t x) (s.field_agrees .c t x)
    (s.field_agrees .b t x) (s.field_agrees .a t x) (s.field_agrees .dc t x)
    (s.field_agrees .db t x) (s.field_agrees .da t x) h₀ h₁ hX

end MigrationGeometry.NormalJacobi.Rounding.Input
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.CertifiedSource.margin
