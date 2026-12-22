import Migration.Carrier.Orbit.FieldTrace

/-! # Right inversion up to both time faces by a continuous trace -/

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

open Reconstruction
variable (D : Background Y A B)

theorem fixed_coefficient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    Coefficient (Icc A B) δ (fun _ => x) :=
  coefficient_mk isCompact_Icc (fun _ _ => contDiffAt_const) fun _ =>
    ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩

theorem applied {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {X : CellPoint → E →L[ℝ] F}
    {f : CellPoint → E} (h : Coefficient (Icc A B) δ X) (s : Coefficient (Icc A B) δ f) :
    Coefficient (Icc A B) δ (fun p => X p (f p)) := by
  have c : ∀ p ∈ region (Icc A B) δ, ContDiffAt ℝ ∞ (fun u => X u (f u)) p :=
    fun p b => (h.smooth _ b).clm_apply (s.smooth _ b)
  refine ⟨c,compact_jets (isCompact_Icc.prod (compact_box isCompact_Icc))
    (fun p hp => c _ ⟨hp.1,hp.2.2.1⟩),?_,?_⟩
  · intro e v b t u a y
    simp only [h.fast e v b t u a y,s.fast e v b t u a y]
  intro e v b t u y a
  simp only [h.slow e v b t u y a,s.slow e v b t u y a]

theorem vertical_coefficient : Coefficient (Icc A B) D.δ (vertical Y) :=
  (Vertical.base_coefficient D.control.base isCompact_Icc D.cycle).add
    ((step_coefficient isCompact_Icc).scalar
      (Vertical.drift_coefficient D.control.base isCompact_Icc D.cycle) isCompact_Icc) isCompact_Icc

theorem high_coefficient :
    Coefficient (Icc A B) δ (fun p => Horizontal.matrix p.2.1) :=
  coefficient_mk isCompact_Icc
    (fun p _ => Horizontal.matrix_smooth.contDiffAt.comp p contDiffAt_snd.fst)
    fun _ => ⟨fun _ _ => Horizontal.matrix_period,fun _ _ _ => rfl⟩

theorem vector_coefficient (i : Column) : Coefficient (Icc A B) D.δ (vector Y i) := by
  rcases i with (⟨r,i⟩|⟨r,i⟩|r)
  · exact fixed_coefficient _
  · exact applied high_coefficient (fixed_coefficient _)
  exact applied (vertical_coefficient D) (fixed_coefficient _)

end

/-! ## Continuous traces of the full jet up to the closed time faces -/

section

open Frequency Evolution LongPeriod CellFourier Wiener
variable {a b : ℝ} {N : ℤ} {j r : ℕ} {p q : ℤ → Paths a b}
  {C L J M δ η : ℝ}

variable {f g : Field a b} {P Q : Pair a b} {ρ : ℝ} (n : 0 < N)

open Reconstruction Assembly TwoModes
variable {Y : ℝ → ℝ → ℂ} {A B : ℝ} {D : Background Y A B}
  (S : Solver D N a b j C L J) (i : Column)

open Modulation

variable (k : Bool) (x : ℝ)

theorem view_time (s : OrderSum (LongPeriod.weight N) j p) :
    Continuous (fun τ => view N p (τ,x)) := by
  have e : (fun τ => view N p (τ,x)) = ⇑(packet N p x) :=
    funext fun _ => (packet_eval x s _).symm
  rw [e]
  exact (packet N p x).continuous

theorem column_time (f : Field a b) : Continuous (fun τ => channel S i f (τ,x)) :=
  view_time x (out_sup S i (coeff_sum N j f)).1

theorem coordinate_time (P : Pair a b) :
    Continuous (fun τ => (coordinate S P i k (τ,x)).re) := by
  simp only [coordinate,re,pairOut,Complex.ofReal_re]
  exact Complex.continuous_re.comp (column_time S i x _)

theorem point_cont (N : ℤ) : Continuous (fun τ : Icc a b => point N τ x) :=
  continuous_const.prodMk (continuous_const.prodMk
    ((continuous_const.mul continuous_subtype_val).prodMk continuous_const))

include S in
theorem in_region (τ : Icc a b) :
    point N τ x ∈ region (Icc A B) D.δ := by
  exact ⟨S.small,S.range τ.property⟩

include S in
theorem along_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : CellPoint → E} (c : Coefficient (Icc A B) D.δ f) :
    Continuous (fun τ : Icc a b => f (point N τ x)) :=
  continuous_iff_continuousAt.mpr fun τ =>
    (c.smooth _ (in_region S x τ)).continuousAt.comp (f:=fun t : Icc a b => point N t x)
      (point_cont x N).continuousAt

theorem trace_time (P : Pair a b) : Continuous (fun τ => trace S P k (τ,x)) :=
  continuous_finsetSum _ fun i _ =>
    (coordinate_time S i k x P).smul (along_cont S x (vector_coefficient D i))

end

/-! ## The right inverse as a trace identity on the whole cylinder -/

section

open Frequency Evolution LongPeriod CellFourier Wiener
variable {a b : ℝ} {N : ℤ} {j r : ℕ} {p q : ℤ → Paths a b}
  {C L J M δ η : ℝ}

variable {f g : Field a b} {P Q : Pair a b} {ρ : ℝ} (n : 0 < N)

open Reconstruction Assembly TwoModes
variable {Y : ℝ → ℝ → ℂ} {A B : ℝ} {D : Background Y A B}
  (S : Solver D N a b j C L J) (i : Column)

open Modulation

variable (k : Bool) (x : ℝ)

theorem on_closed_time {E : Type*} [TopologicalSpace E] [T2Space E]
    {f g : Icc a b → E} (l : a < b) (u : Continuous f) (v : Continuous g)
    (h : ∀ τ : Icc a b, (τ:ℝ) ∈ Ioo a b → f τ = g τ) : f = g := by
  have e : EqOn (f ∘ projIcc a b l.le) (g ∘ projIcc a b l.le) (Ioo a b) := by
    intro t ht
    simp only [Function.comp_apply,projIcc_of_mem _ (Ioo_subset_Icc_self ht)]
    exact h _ ht
  have m := e.closure (u.comp continuous_projIcc) (v.comp continuous_projIcc)
  rw [closure_Ioo l.ne] at m
  funext τ
  simpa only [Function.comp_apply,projIcc_of_mem _ τ.property] using m τ.property

include S in
theorem time_lt : a < b := by
  apply lt_of_mul_lt_mul_left _ S.clock.pos.le
  rw [S.clock.left,S.clock.right]
  exact D.lt

theorem trace_inverse (h : Cap N j (P k) M) (τ : Icc a b) :
    original Y (point N τ x) (trace S P k (τ,x)) = (P k (τ,x)).re := by
  let f (t : Icc a b) := original Y (point N t x) (trace S P k (t,x))
  let p := coeff N j (P k)
  have r := coeff_sum N j (P k)
  have c : Continuous f :=
    (along_cont S x (D.control.normalized_coefficient D.cycle isCompact_Icc)).clm_apply
      (trace_time S k x P)
  have e : f = fun t => (view N p (t,x)).re := by
    apply on_closed_time (time_lt S) c (Complex.continuous_re.comp (view_time x r))
    intro t ht
    have a := S.fields_inverse x r ht
    rw [signal_eq] at a
    unfold f
    rw [← actual_trace S P k t x ht]
    exact a
  exact (congrFun e τ).trans (congrArg (fun u : Field a b => (u (τ,x)).re) (coeff_view h))

end

/-! ## The polynomial derivative on the closed time interval exactly recovers the forcing -/

section

open Frequency Evolution LongPeriod CellFourier Wiener
variable {a b : ℝ} {N : ℤ} {j r : ℕ} {p q : ℤ → Paths a b}
  {C L J M δ η : ℝ}

variable {f g : Field a b} {P Q : Pair a b} {ρ : ℝ} (n : 0 < N)

open Reconstruction Assembly TwoModes
variable {Y : ℝ → ℝ → ℂ} {A B : ℝ} {D : Background Y A B}
  (S : Solver D N a b j C L J) (i : Column)

open Modulation

variable (k : Bool) (x : ℝ)

theorem closed_derivative (h : Cap N j (P k) M) (y : Cylinder a b) :
    let p := point N y.1 y.2
    HasDerivAt (fun r : ℝ => Wiener.Polynomial.evaluate Y p
        (expanded Y p + r • trace S P k y)) (P k y).re 0 := by
  have w := S.positive
  have v : (N:ℝ)⁻¹ ≠ 0 := by positivity
  exact (Wiener.Polynomial.match_derivative D.control D.cycle D.follows S.small v
    (S.range y.1.property) y.2 (trace S P k y)).congr_deriv (trace_inverse S k y.2 h y.1)

include n in
theorem each_cap (h : Strong N j P M) : Cap N j (P k) M := by
  cases k
  · simpa only [one_mul] using (h.strong_weak n).base
  exact h.total

end

end Orbit

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Orbit.vector_coefficient
#print axioms MigrationGeometry.Carrier.Orbit.trace_time
#print axioms MigrationGeometry.Carrier.Orbit.along_cont
#print axioms MigrationGeometry.Carrier.Orbit.trace_inverse
#print axioms MigrationGeometry.Carrier.Orbit.closed_derivative
