import Migration.CubicRoute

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

/-- The prescribed integer mesh, with no extra geometric witnesses. -/
structure Cell where
  d : ℕ
  k : ℕ
  n : ℕ
deriving Inhabited

/-- Five dyadic upper bounds for an angular residual, the tangent mean,
the outgoing chord, one load and the accumulated load. -/
structure Ticket where
  a : ℕ
  g : ℕ
  o : ℕ
  q : ℕ
  w : ℕ

def H : ℕ := 2*timeScale
def K : ℕ := 4096
def D : ℕ := 4*10^12
def unitDen : ℕ := 2^160

def first : Ticket := ⟨0,0,(8*31*unitDen+10^34-1)/10^34,0,0⟩
def readAt (tab : List Ticket) (i : ℕ) := tab[i]?.getD first

def toAccount (v next : Ticket) : Account :=
  ⟨v.a/(unitDen:ℝ),v.g/(unitDen:ℝ),0,0,0,next.o/(unitDen:ℝ)⟩

def upNum (u : Cubic) : ℕ := (3990000000000-u.peakNumerator).toNat
def lowNum (u : Cubic) : ℕ := (3990000000000+u.troughNumerator).toNat

def incTest (d : ℕ) (x y : ℤ) : Prop :=
  (3*(y-x)+20000000)*(H:ℤ) ≤ 2000000000*(d:ℤ)*10^12

instance (d : ℕ) (x y : ℤ) : Decidable (incTest d x y) := by unfold incTest; infer_instance

def meshTest (c : Cell) (u : Cubic) : Bool :=
  decide (c.k ≤ 263*K ∧ incTest c.d u.a u.b ∧ incTest c.d u.b u.c ∧ incTest c.d u.c u.d)

def weightTest (c : Cell) (u : Cubic) (v next : Ticket) : Bool :=
  let L := lowNum u
  let U := upNum u
  decide (0 < U ∧ 0 < L ∧ 0 < v.a ∧ 10^18*v.g ≤ unitDen ∧
    next.o*U^4+8*D^4*v.a ≤ v.o*U^4 ∧ v.o*D^4 ≤ 8*L^4*v.g ∧ 4*v.q ≤ 5*c.n)

def costTest (c : Cell) (u : Cubic) (v : Ticket) : Bool :=
  decide ((8*D^4)^3 * (unitDen+v.g) * (v.a*(H*K^3)+c.d*v.g*185*c.k^3)^2 ≤
    (upNum u ^ 4)^3 * unitDen * (v.q*(H*K^3))^2)

def stepTest (c : Cell) (v next : Ticket) : Bool :=
  let z := 1000*H*K^4
  let x := 1005*c.d*c.k^4
  decide ((2*z+x)*(v.q+next.w)+x*v.w ≤ 2*z*v.w ∧ 10^6*c.k^2*v.w ≤ unitDen*K^2)

def valid (c : Cell) (u : Cubic) (v next : Ticket) :=
  meshTest c u && weightTest c u v next && costTest c u v && stepTest c v next

theorem constants : 0 < H ∧ 0 < K ∧ 0 < D ∧ 0 < unitDen ∧
    8*31*unitDen ≤ first.o*10^34 ∧ first.w = 0 := by decide +kernel

end Archive.Book

end MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun
#print axioms MigrationGeometry.NormalJacobi.Rounding.Input.Launch.Slab000.ReferenceRun.Archive.Book.constants
