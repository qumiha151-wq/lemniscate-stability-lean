import Migration.Carrier.Orbit.PairedCoordinates

/-! # The entire trace of the five geometric fields and its interior realization -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Orbit

section

open Modulation PhaseLinear CellFourier
variable {Y : ℝ → ℝ → ℂ} {A B δ : ℝ}

def vertical (Y : ℝ → ℝ → ℂ) (p : CellPoint) : Vertical.RealJet →L[ℝ] Fields :=
  Vertical.baseMap Y p + p.1 • Vertical.driftMap Y p

def combine (Y : ℝ → ℝ → ℂ) (p : CellPoint) (a b w : ℂ)
    (q : Horizontal.High) (v : Vertical.RealJet) :=
  Horizontal.low a b w + Horizontal.high p.2.1 q + vertical Y p v

def lower (i : Bool) : Fin 3 → Fields
  | 0 => Modulation.Scale.column (PhaseLinear.axis i / drift)
  | 1 => Horizontal.secondTime (PhaseLinear.axis i) 0
  | 2 => Horizontal.secondTime 0 (PhaseLinear.axis i)

def vector (Y : ℝ → ℝ → ℂ) : Column → CellPoint → Fields
  | .inl (r,i) => fun _ => lower i r
  | .inr (.inl (r,i)) => fun p => Horizontal.matrix p.2.1 (position (PhaseLinear.axis i) r)
  | .inr (.inr r) => fun p => vertical Y p (position (1:ℝ) r)

theorem axes (f : ℂ → Fields) (z : ℂ) (h : f z = z.re • f 1 + z.im • f Complex.I) :
    ∑ i, coord z i • f (PhaseLinear.axis i) = f z := by
  rw [Fintype.sum_bool,add_comm]
  exact h.symm

theorem low_sum (Y : ℝ → ℝ → ℂ) (p : CellPoint) (a b w : ℂ)
    (q : Horizontal.High) (v : Vertical.RealJet) :
    (∑ s : Fin 3 × Bool, inputAt 1 a b w q v (.inl s) • vector Y (.inl s) p) =
      Horizontal.low a b w := by
  rw [Fintype.sum_prod_type,Fin.sum_univ_three]
  simp only [inputAt,one_pow,one_mul,vector,lower]
  rw [axes (fun z => Modulation.Scale.column (z / drift)) a,
    axes (fun z => Horizontal.secondTime z 0) b,axes (fun z => Horizontal.secondTime 0 z) w]
  · simp [Horizontal.low,Horizontal.secondTime,Modulation.Scale.column]
  · simp [Horizontal.secondTime,Prod.smul_mk,Complex.real_smul,Complex.re_add_im]
  · simpa [Horizontal.secondTime,Prod.smul_mk] using divided_axes b
  simpa [Modulation.Scale.column,Prod.smul_mk] using divided_axes a

end

/-! ## Evaluation of a sum of the real axes in the original geometric fields -/

section

open Modulation PhaseLinear CellFourier
variable {Y : ℝ → ℝ → ℂ} {A B δ : ℝ}

variable (Y : ℝ → ℝ → ℂ) (p : CellPoint) (a b w : ℂ)
    (q : Horizontal.High) (v : Vertical.RealJet)

theorem positions {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (E × E × E × E × E × E) →L[ℝ] Fields)
    (z : E × E × E × E × E × E) :
    ∑ i, T (position (select z i) i) = T z := by
  rw [Fin.sum_univ_six,← map_add,← map_add,← map_add,← map_add,← map_add]
  congr 1
  ext <;> simp [position,select]

theorem high_axes (T : Horizontal.High →L[ℝ] Fields) (z : ℂ) (r : Fin 6) :
    ∑ i, coord z i • T (position (PhaseLinear.axis i) r) = T (position z r) := by
  apply axes (fun u => T (position u r)) z
  rw [← map_smul,← map_smul,← map_add]
  congr 1
  fin_cases r <;> simp [position,Prod.smul_mk,Complex.real_smul,Complex.re_add_im]

theorem high_sum :
    (∑ s : Fin 6 × Bool, inputAt 1 a b w q v (.inr (.inl s)) • vector Y (.inr (.inl s)) p) =
      Horizontal.high p.2.1 q := by
  rw [Fintype.sum_prod_type]
  change (∑ r, ∑ i, coord (select q r) i • Horizontal.matrix p.2.1
    (position (PhaseLinear.axis i) r)) = _
  simp only [high_axes,positions]
  rw [Horizontal.matrix_apply]

theorem normal_sum :
    (∑ r : Fin 6, inputAt 1 a b w q v (.inr (.inr r)) • vector Y (.inr (.inr r)) p) =
      vertical Y p v := by
  rw [← positions (vertical Y p) v]
  apply Finset.sum_congr rfl
  intro r _
  simp only [inputAt,one_mul,vector]
  rw [position_scalar (select v r),map_smul]

theorem vector_sum :
    (∑ i, inputAt 1 a b w q v i • vector Y i p) = combine Y p a b w q v := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,low_sum,high_sum,normal_sum,combine,add_assoc]

end

/-! ## The actual unscaled five-component jet and its real columns -/

section

open Frequency Evolution LongPeriod CellFourier Wiener
variable {a b : ℝ} {N : ℤ} {j r : ℕ} {p q : ℤ → Paths a b}
  {C L J M δ η : ℝ}

variable {f g : Field a b} {P Q : Pair a b} {ρ : ℝ} (n : 0 < N)

open Reconstruction Assembly TwoModes
variable {Y : ℝ → ℝ → ℂ} {A B : ℝ} {D : Background Y A B}
  (S : Solver D N a b j C L J) (i : Column)

open Modulation

abbrev Section (a b : ℝ) := Bool → Cylinder a b → Fields

def trace (S : Solver D N a b j C L J) (P : Pair a b) : Section a b :=
  fun k y => ∑ i, (coordinate S P i k y).re • vector Y i (point N y.1 y.2)

theorem trace_sub (p : Strong N j P M) {R : ℝ} (q : Strong N j Q R) :
    trace S (P-Q) = trace S P - trace S Q := by
  funext k y
  simp only [trace,coordinate_sub S _ p q,Pi.sub_apply,Complex.sub_re,sub_smul,Finset.sum_sub_distrib]

theorem trace_zero : trace S 0 = 0 := by
  funext k y
  simp [trace,coordinate_zero]

theorem raw_real (τ : Icc a b) (x : ℝ) (N : ℤ) (y z : Macro.Slot → Paths a b)
    (p q : ℤ → Paths a b) (i : Column) :
    (value N (raw N y z p q i) τ x).re =
      inputAt 1 (planeJet N 1 y τ x) (planeJet N 2 y τ x) (planeJet N 0 z τ x)
        (jetH N y z τ x) (jetV N p q τ x) i := by
  rcases i with (⟨r,i⟩ | ⟨r,i⟩ | r) <;> fin_cases r <;>
    simp [raw,inputAt,low,higherPlane,normal,jetH,jetV,select,realJet,plane_component]

def solution (S : Solver D N a b j C L J) (f : Field a b) : Response N a b j :=
  S.apply (coeff_sum N j f)

theorem trace_eq (P : Pair a b) (k : Bool) (y : Cylinder a b) :
    let W := solution S (P k)
    let τ := y.1
    let x := y.2
    trace S P k y = combine Y (point N τ x) (planeJet N 1 W.y τ x) (planeJet N 2 W.y τ x)
      (planeJet N 0 W.z τ x) (jetH N W.y W.z τ x) (jetV N W.p W.q τ x) := by
  intro W τ x
  rw [← vector_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [coordinate,re,Complex.ofReal_re,pairOut,channel,view,out,raw_real]
  rfl

end

/-! ## Identification with ordinary derivatives at all interior times -/

section

open Frequency Evolution LongPeriod CellFourier Wiener
variable {a b : ℝ} {N : ℤ} {j r : ℕ} {p q : ℤ → Paths a b}
  {C L J M δ η : ℝ}

variable {f g : Field a b} {P Q : Pair a b} {ρ : ℝ} (n : 0 < N)

open Reconstruction Assembly TwoModes
variable {Y : ℝ → ℝ → ℂ} {A B : ℝ} {D : Background Y A B}
  (S : Solver D N a b j C L J) (i : Column)

open Modulation

def shift (S : Solver D N a b j C L J) (f : Field a b) : ℝ → ℝ → ℂ :=
  (solution S f).displacement Y

theorem actual_trace (P : Pair a b) (k : Bool) (τ : Icc a b) (x : ℝ) (h : (τ:ℝ) ∈ Ioo a b) :
    fields (shift S (P k)) τ x = trace S P k (τ,x) := by
  let W := solution S (P k)
  have t := S.range τ.property
  have d := Fourth.decomposition D.control.base t (W.six _) (W.pair x h) (W.V_time x h)
  have w : Vertical.entries (W.V τ) x (W.w τ x) = jetV N W.p W.q τ x :=
    micro_at W.le x W.normal τ
  rw [trace_eq]
  change fields (both Y (N:ℝ)⁻¹ W.U W.V) τ x = _
  rw [d,w,Response.U,high_at W.le x W.plane τ h,da_eq W.le W.plane (by decide),
    da_eq W.le W.plane (by decide),time_derivative W.le W.plane h (by decide)]
  simp only [horizontal_at]
  rfl

theorem shift_regular (f : Field a b) {t : ℝ} (v : t ∈ Ioo a b) (x : ℝ) :
    ContDiff ℝ 4 (shift S f t) ∧ DifferentiableAt ℝ (fun u => shift S f u x) t :=
  S.regular x (coeff_sum N j f) v

end

end Orbit

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Orbit.low_sum
#print axioms MigrationGeometry.Carrier.Orbit.vector_sum
#print axioms MigrationGeometry.Carrier.Orbit.trace_sub
#print axioms MigrationGeometry.Carrier.Orbit.trace_zero
#print axioms MigrationGeometry.Carrier.Orbit.trace_eq
#print axioms MigrationGeometry.Carrier.Orbit.actual_trace
#print axioms MigrationGeometry.Carrier.Orbit.shift_regular
