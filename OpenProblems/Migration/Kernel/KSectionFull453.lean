import Wire
import Migration.FastRateFinal

open MigrationGeometry.RestartDuhamel
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
open MigrationWitness.Wire
namespace MigrationWitness
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace P453
def rawL : Nat := angleNat% "packed/p453/l.bin"
def rawR : Nat := angleNat% "packed/p453/r.bin"
def rawQ : Nat := angleNat% "packed/p453/q.bin"
def rawB : Nat := angleNat% "packed/p453/b.bin"
def rawP : Nat := angleNat% "packed/p453/p.bin"
def rawMu : Nat := angleNat% "packed/p453/mu.bin"

def trial := piece 111 18 100 100 7228154226 rawL rawR rawQ rawB rawP rawMu
def limits : Band.Limits := ⟨489050155761026526720519014173218828265610907309071234970827130144146166458211765254109165781985243035437969172475535954944,1532426846675367820968117608364716200281090861859674827031253468988658569863792134568199699672094637651299480360845257626183904,3496200307506851588613471980218879449231963084681562835417572052229844108050204257609267828635994189776181438865563572556464483801013764823040⟩
open MigrationGeometry.RestartDuhamel.ExactInitial.Packed
open AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds
open ProductTest SpectralCap
open MigrationGeometry.RestartDuhamel.AngleRecovery.Parametric.AngularPiece.Discount.Grid.Bounds.ProductTest
set_option pp.maxSteps 1300
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

open Lean Meta Elab Term in
elab "verify_pair% " t:term : term => do
  let e ← elabTermEnsuringType t (some (mkConst ``StatsPair))
  let e ← instantiateMVars e
  let val ← unsafe Meta.evalExpr StatsPair (mkConst ``StatsPair) e
  let code (v : Stats) : Lean.Expr :=
    mkApp3 (mkConst ``Stats.mk) (mkRawNatLit v.deg) (mkRawNatLit v.cap)
      (if v.val < 0 then mkApp (mkConst ``Int.negSucc) (mkRawNatLit (v.val.natAbs - 1))
       else mkApp (mkConst ``Int.ofNat) (mkRawNatLit v.val.natAbs))
  let out ← mkAppM ``Prod.mk #[code val.1,code val.2]
  let ty ← mkEq e out
  let pf ← mkEqRefl out
  let n ← withOptions (Elab.async.set · false) do
    mkAuxLemma [] ty pf
  return mkConst n

open Lean Meta Elab Term in
elab "direct_kernel" : term <= ty => do
  let ty ← instantiateMVars ty
  let pf ← mkDecideProof ty
  let n ← withOptions (Elab.async.set · false) do
    mkAuxLemma [] ty pf
  return mkConst n

theorem accepted : FastTime.Rate.accepts trial limits 703 = true := by
  simp only [FastTime.Rate.accepts]
  have r0 := verify_pair% (FastTime.angle 704 (stride 111) 111 18 1 trial.a)
  rw [r0]
  have r1 := verify_pair% (FastTime.even 704 (stride 111) 111 trial.b)
  rw [r1]
  have r2 := verify_pair% (FastTime.angle 704 (stride 111) 111 18 2 trial.a)
  rw [r2]
  have r3 := verify_pair% (FastTime.constant 704 (stride 111) trial.μ)
  rw [r3]
  have r4 := verify_pair% (FastTime.even 704 (stride 111) 111 (slopeRows trial.p))
  rw [r4]
  have r5 := verify_pair% (FastTime.angle 704 (stride 111) 111 18 4 trial.a)
  rw [r5]
  have r6 := verify_pair% (FastTime.even 704 (stride 111) 111 trial.p)
  rw [r6]
  have r7 := verify_pair% (FastTime.even 704 (stride 111) 111 (slopeRows trial.b))
  rw [r7]
  have r8 := verify_pair% (FastTime.Rate.speed 704 (stride 111) 111 18 0 trial.a)
  rw [r8]
  exact direct_kernel
#print axioms accepted
theorem actual : trial.Checks (limits.errors 703 111) :=
  FastTime.Rate.sound (u:=trial) (l:=limits) (w:=703) accepted
#print axioms actual
end P453
end MigrationWitness
