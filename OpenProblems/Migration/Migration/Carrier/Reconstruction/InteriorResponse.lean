import Migration.Carrier.Reconstruction.ActualJets

/-! # A periodic right inverse in physical functions, with continuous derivative traces -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Reconstruction

section

open Frequency Evolution LongPeriod CellFourier
variable {N : ℤ} {a b t : ℝ} {j k r : ℕ} {p q : ℤ → Paths a b}
  (l : a ≤ b) (x : ℝ)

open Assembly TwoModes Macro
variable {C η : ℝ} {y z : Slot → Paths a b}

structure Response (N : ℤ) (a b : ℝ) (j : ℕ) where
  le : a ≤ b
  y : Slot → Paths a b
  z : Slot → Paths a b
  p : ℤ → Paths a b
  q : ℤ → Paths a b
  L : ℝ
  plane : Domain N j y z
  normal : Assembly.Vertical N (supScale a b) j p q L

namespace Response
variable (W : Response N a b j)

def U := horizontal N W.le W.y 0
def V := micro W.normal W.le
def w (t x : ℝ) := (signal N W.le W.q t x).re

theorem U_periodic (n : 0 < N) (t : ℝ) :
    Function.Periodic (W.U t) ((N:ℝ)*(2*π)) := by
  intro x
  simp only [U,horizontal,signal_cycle W.le n _ t x]

theorem V_periodic (n : 0 < N) (t : ℝ) :
    Function.Periodic (W.V t).v ((N:ℝ)*(2*π)) := by
  intro x
  simp only [V,micro,height,signal_cycle W.le n _ t x]

theorem U_joint (s : r ≤ 6) :
    Continuous (Function.uncurry (horizontal N W.le W.y r)) :=
  horizontal_cont W.le (W.plane.space r s)

theorem V_joint (s : r ≤ 4) :
    Continuous (Function.uncurry (height N W.le W.p r)) :=
  height_joint W.le W.normal s

theorem Ut_joint (s : r ≤ 4) :
    Continuous (Function.uncurry (horizontal N W.le W.z r)) :=
  horizontal_cont W.le (W.plane.time r s)

theorem w_joint : Continuous (Function.uncurry W.w) :=
  Complex.continuous_re.comp (signal_joint W.le W.normal.time)

theorem V_time (h : t ∈ Ioo a b) :
    HasDerivAt (fun t => (W.V t).v x) (W.w t x) t :=
  micro_time W.le x W.normal h

theorem U_time (h : t ∈ Ioo a b) (s : r ≤ 4) :
    HasDerivAt (fun t => horizontal N W.le W.y r t x) (horizontal N W.le W.z r t x) t :=
  horizontal_time W.le x (W.plane.space r (by omega)) (W.plane.time r s) W.plane.motion h

theorem realized (R : Modulation.Remainders) (Y : ℝ → ℝ → ℂ)
    (τ : Icc a b) (h : (τ:ℝ) ∈ Ioo a b) :
    R.value Y W.U W.V (W.w τ x) (N:ℝ)⁻¹ τ x = realLaw R Y N W.y W.z W.p W.q τ x :=
  applies W.le x W.plane W.normal R Y τ h

end Response

end

/-! ## An interior solution for arbitrary summable forcing and for the moving defect -/

section

open Frequency Evolution LongPeriod CellFourier
variable {N : ℤ} {a b t : ℝ} {j k r : ℕ} {p q : ℤ → Paths a b}
  (l : a ≤ b) (x : ℝ)

open Assembly TwoModes Macro
variable {C η : ℝ} {y z : Slot → Paths a b}

open PhaseLinear
variable {A B d L J : ℝ} {H : Tangent} {Y : ℝ → ℝ → ℂ}
  {g : Dilation A B a b (TwoModes.rate N)} {c : Rate H.c A B d}
  {R : Modulation.Remainders} {M : Column → ℝ}
  (D : Answer g c R j M η C L J) (s : OrderSum (weight N) j p)
  (n : 0 < N) (r₀ : 0 < η) (u : η ≤ 1/2) (h : H.Fits Y A B)

def response : Response N a b j where
  le := g.le
  y := D.sup.y p
  z := D.sup.z p
  p := D.sup.U p
  q := D.sup.u p
  L := L * orderNorm (weight N) j p
  plane := plane_domain D.proof s
  normal := (D.proof.sup s).2.1

include n r₀ u h

theorem interior_equation (v : t ∈ Ioo a b) :
    let W := response D s
    R.value Y W.U W.V (W.w t x) (N:ℝ)⁻¹ t x = (signal N g.le p t x).re := by
  let τ : Icc a b := ⟨t,Ioo_subset_Icc_self v⟩
  have a := (response D s).realized x R Y τ v
  exact (a.trans (Answer.pointwise τ x g n r₀ u c D h s)).trans (congrArg Complex.re (signal_eq g.le N p τ x).symm)

theorem represented {f : ℝ → ℝ → ℂ} (z : Represents N p f) (v : t ∈ Ioo a b) :
    let W := response D s
    R.value Y W.U W.V (W.w t x) (N:ℝ)⁻¹ t x = (f t x).re := by
  let τ : Icc a b := ⟨t,Ioo_subset_Icc_self v⟩
  exact (interior_equation x D s n r₀ u h v).trans
    (congrArg Complex.re ((signal_eq g.le N p τ x).trans (z.eval τ x)))

theorem on_defect {K : ℝ} (z : Expansion N j p (errorField Y (N:ℝ)⁻¹) K)
    (v : t ∈ Ioo a b) :
    let W := response D z.sum
    R.value Y W.U W.V (W.w t x) (N:ℝ)⁻¹ t x =
      Modulation.normalized Y (Modulation.track Y (N:ℝ)⁻¹) (N:ℝ)⁻¹ t x :=
  represented x D z.sum n r₀ u h z.value v

end

end Reconstruction

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Reconstruction.Response.U_periodic
#print axioms MigrationGeometry.Carrier.Reconstruction.Response.V_periodic
#print axioms MigrationGeometry.Carrier.Reconstruction.Response.U_joint
#print axioms MigrationGeometry.Carrier.Reconstruction.Response.V_joint
#print axioms MigrationGeometry.Carrier.Reconstruction.Response.Ut_joint
#print axioms MigrationGeometry.Carrier.Reconstruction.Response.w_joint
#print axioms MigrationGeometry.Carrier.Reconstruction.Response.V_time
#print axioms MigrationGeometry.Carrier.Reconstruction.Response.U_time
#print axioms MigrationGeometry.Carrier.Reconstruction.Response.realized
#print axioms MigrationGeometry.Carrier.Reconstruction.interior_equation
#print axioms MigrationGeometry.Carrier.Reconstruction.represented
#print axioms MigrationGeometry.Carrier.Reconstruction.on_defect
