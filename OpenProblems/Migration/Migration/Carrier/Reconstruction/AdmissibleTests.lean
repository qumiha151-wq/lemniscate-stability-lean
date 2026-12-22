import Migration.Carrier.Reconstruction.HorizontalJets

/-! # Right inversion supplies admissible directions of the actual normal equation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Reconstruction

section

open Modulation
namespace Fourth
variable {U : ℝ → ℝ → ℂ} {τ x : ℝ}

variable {Y : ℝ → ℝ → ℂ} {V : ℝ → Jet} {J : Set ℝ} {δ e w : ℝ}

theorem restore {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (n : ℕ) (d : ∀ x, HasDerivAt f (g x) x) (h : ContDiff ℝ n g) :
    ContDiff ℝ ((n:ℕ∞ω)+1) f := by
  refine contDiff_succ_iff_deriv.mpr ⟨fun x => (d x).differentiableAt,?_,?_⟩
  · intro v
    simp at v
  rwa [show deriv f = g from funext fun x => (d x).deriv]

theorem jet_four (V : Jet) : ContDiff ℝ 4 V.v :=
  restore 3 V.dv (restore 2 V.du (restore 1 V.dw (restore 0 V.dz (contDiff_zero.mpr V.cr))))

theorem normal_four (d : RegularOn Y J) (h : slowTime e τ ∈ J) (V : ℝ → Jet) :
    ContDiff ℝ 4 (Vertical.lift Y e V τ) :=
  ((finite (Vertical.amplitude_smooth d h) 4).mul (contDiff_const.mul (finite T_smooth 4))).mul
    (Complex.ofRealCLM.contDiff.comp (jet_four _))

variable (d : RegularOn Y J) (h : slowTime e τ ∈ J)
  (u : ContDiff ℝ 6 (U τ)) (s : TimePair U τ x)
  (v : HasDerivAt (fun t => (V t).v x) w τ)
include d h

include u in
theorem both_four (V : ℝ → Jet) : ContDiff ℝ 4 (both Y e U V τ) :=
  (lift_four u).add (normal_four d h V)

include s v

theorem both_deriv : DifferentiableAt ℝ (fun t => both Y e U V t x) τ :=
  (lift_velocity s).differentiableAt.add
    (Vertical.moving_d (Vertical.amplitude_time d h x).differentiableAt v).differentiableAt

include u in
theorem decomposition :
    let p := (e,x,slowTime e τ,e*x)
    let a := Vertical.entries (V τ) x w
    fields (both Y e U V) τ x =
      Horizontal.low (da U τ x) (da (da U) τ x) (dt U τ x) + Horizontal.high x (Horizontal.extra U τ x)
        + (Vertical.baseMap Y p a + e • Vertical.driftMap Y p a) := by
  intro p a
  have f := fields_add (X:=Horizontal.lift U) (H:=Vertical.lift Y e V)
    (lift_four u) (normal_four d h V) (lift_velocity s).differentiableAt
    (Vertical.moving_d (Vertical.amplitude_time d h x).differentiableAt v).differentiableAt
  rw [both,f,lift_fields u s,Vertical.lift_fields d h v]

end Fourth

end

/-! ## An exact coefficient formula and directional derivative for finite tests -/

section

open Modulation
namespace Fourth
variable {U : ℝ → ℝ → ℂ} {τ x : ℝ}

variable {Y : ℝ → ℝ → ℂ} {V : ℝ → Jet} {J : Set ℝ} {δ e w : ℝ}

def Exact (Y : ℝ → ℝ → ℂ) (J : Set ℝ) (δ : ℝ) (R : Remainders) :=
  ∀ e ∈ Icc (-δ) δ, ∀ τ, slowTime e τ ∈ J → ∀ x U (V : ℝ → Jet) w,
    ContDiff ℝ 6 (U τ) → TimePair U τ x → HasDerivAt (fun s => (V s).v x) w τ →
    original Y (e,x,slowTime e τ,e*x) (fields (both Y e U V) τ x) =
      R.value Y U V w e τ x

variable (c : Control Y J δ) (r : Cyclic Y)
include c r

theorem coefficients (m : IsCompact J) :
    ∃ R : Remainders, R.Controlled J δ ∧ Exact Y J δ R := by
  obtain ⟨A,B,D,d,i,j,f⟩ := Horizontal.normalized c r m
  obtain ⟨L,l,g⟩ := Vertical.normalized c r m
  refine ⟨⟨A,B,D,L⟩,⟨d,i,j,l⟩,?_⟩
  intro e he τ ht x U V w u s v
  let p := (e,x,slowTime e τ,e*x)
  have hp : p ∈ region J δ := ⟨he,ht⟩
  rw [decomposition c.base ht u s v,map_add,f p hp,g p hp (V τ) w]
  rfl

theorem differential (f : Follows Y J) {R : Remainders} (m : Exact Y J δ R)
    (he : e ∈ Icc (-δ) δ) (b : e ≠ 0) (ht : slowTime e τ ∈ J)
    (u : ContDiff ℝ 6 (U τ)) (s : TimePair U τ x)
    (v : HasDerivAt (fun t => (V t).v x) w τ) :
    HasDerivAt (fun y => normalized Y (perturb (track Y e) (both Y e U V) y) e τ x)
      (R.value Y U V w e τ x) 0 :=
  (normalized_d c r f he b ht (H:=both Y e U V)
    (both_four c.base ht u V) (both_deriv c.base ht s v)).congr_deriv
      (m e he τ ht x U V w u s v)

end Fourth

end

/-! ## Every response is an admissible test -/

section

open Frequency Evolution LongPeriod CellFourier
variable {N : ℤ} {a b t : ℝ} {j k r : ℕ} {p q : ℤ → Paths a b}
  (l : a ≤ b) (x : ℝ)

open Assembly TwoModes Macro
variable {C η : ℝ} {y z : Slot → Paths a b}

variable (W : Response N a b j)

namespace Response

theorem six (t : ℝ) : ContDiff ℝ 6 (W.U t) := by
  have d (r : ℕ) (h : r < 6) (x : ℝ) :=
    horizontal_space W.le (W.plane.space r h.le) (W.plane.space _ h) t x
  have c : Continuous (horizontal N W.le W.y 6 t) :=
    (W.U_joint le_rfl).comp (f := fun x => (t,x)) (continuous_const.prodMk continuous_id)
  exact Fourth.restore 5 (d 0 (by decide)) (Fourth.restore 4 (d 1 (by decide))
    (Fourth.restore 3 (d 2 (by decide)) (Fourth.restore 2 (d 3 (by decide))
    (Fourth.restore 1 (d 4 (by decide)) (Fourth.restore 0 (d 5 (by decide))
    (contDiff_zero.mpr c))))))

theorem pair (v : t ∈ Ioo a b) : Fourth.TimePair W.U t x := by
  constructor
  · exact (W.U_time x v (r:=0) (by decide)).differentiableAt
  · rw [U,da_eq W.le W.plane (by decide)]
    exact (W.U_time x v (r:=1) (by decide)).differentiableAt
  rw [U,da_eq W.le W.plane (by decide),da_eq W.le W.plane (by decide)]
  exact (W.U_time x v (r:=2) (by decide)).differentiableAt

open Modulation

def displacement (Y : ℝ → ℝ → ℂ) := both Y (N:ℝ)⁻¹ W.U W.V

theorem regularity {Y : ℝ → ℝ → ℂ} {J : Set ℝ} (d : RegularOn Y J)
    (h : slowTime (N:ℝ)⁻¹ t ∈ J) (v : t ∈ Ioo a b) :
    ContDiff ℝ 4 (W.displacement Y t) ∧ DifferentiableAt ℝ (fun s => W.displacement Y s x) t :=
  ⟨Fourth.both_four d h (W.six t) _,Fourth.both_deriv d h (W.pair x v) (W.V_time x v)⟩

end Response

end

end Reconstruction

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Reconstruction.Fourth.jet_four
#print axioms MigrationGeometry.Carrier.Reconstruction.Fourth.both_four
#print axioms MigrationGeometry.Carrier.Reconstruction.Fourth.both_deriv
#print axioms MigrationGeometry.Carrier.Reconstruction.Fourth.decomposition
#print axioms MigrationGeometry.Carrier.Reconstruction.Fourth.coefficients
#print axioms MigrationGeometry.Carrier.Reconstruction.Fourth.differential
#print axioms MigrationGeometry.Carrier.Reconstruction.Response.six
#print axioms MigrationGeometry.Carrier.Reconstruction.Response.pair
#print axioms MigrationGeometry.Carrier.Reconstruction.Response.regularity
