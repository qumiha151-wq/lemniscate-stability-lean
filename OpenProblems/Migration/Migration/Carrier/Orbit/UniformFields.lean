import Migration.Carrier.Orbit.FiveBounds

/-! # A constant independent of the period for all coefficients, base fields and variations -/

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

open Wiener

def coeffAt (Y : ℝ → ℝ → ℂ) : Fin 5 → CellPoint → ℂ
  | 0 => Modulation.factor Y
  | 1 => fun p => (Modulation.factor Y p)⁻¹
  | 2 => fun p => Wiener.Polynomial.scale (Modulation.factor Y p) ‖(sample Y p).z‖
  | 3 => fun p => (k p.2.1:ℂ)
  | 4 => fun p => T p.2.1

theorem factor_coeff : Coefficient (Icc A B) D.δ (Modulation.factor Y) := by
  apply coefficient_mk isCompact_Icc
  · intro p hp
    exact (D.control.base.sample_smooth (p:=p) hp.2).value contDiffAt_fst
  intro e
  exact (D.cycle.repeats e).comp (fun y => y.value e)

theorem invert_coeff : Coefficient (Icc A B) D.δ (fun p => (Modulation.factor Y p)⁻¹) := by
  apply coefficient_mk isCompact_Icc
  · intro p hp
    simpa only [one_div] using divC (contDiffAt_const (c:=(1:ℂ)))
      ((factor_coeff D).smooth p hp) (D.control.full D.cycle hp)
  intro e
  exact (D.cycle.repeats e).comp (fun y => (y.value e)⁻¹)

theorem weight_coeff : Coefficient (Icc A B) D.δ (coeffAt Y 2) := by
  apply coefficient_mk isCompact_Icc
  · intro p hp
    have d := D.control.full D.cycle hp
    have v : (sample Y p).z ≠ 0 := D.control.base.regular _ hp.2 _
    have t := (((factor_coeff D).smooth p hp).norm ℝ d).pow 9
    have u := (D.control.base.sample_smooth (p:=p) hp.2).z.norm ℝ v
    exact castC ((t.mul u).inv (mul_ne_zero (pow_ne_zero 9 (norm_ne_zero_iff.mpr d))
      (norm_ne_zero_iff.mpr v)))
  intro e
  exact (D.cycle.repeats e).comp
    (fun y => (Wiener.Polynomial.scale (y.value e) ‖y.z‖:ℂ))

theorem coeffAt_regular (m : Fin 5) : Coefficient (Icc A B) D.δ (coeffAt Y m) := by
  fin_cases m
  · exact factor_coeff D
  · exact invert_coeff D
  · exact weight_coeff D
  · exact coefficient_mk isCompact_Icc
      (fun p _ => castC (k_smooth.contDiffAt.comp p contDiffAt_snd.fst))
      (fun _ => ⟨fun _ _ x => congrArg Complex.ofReal (k_period x),fun _ _ _ => rfl⟩)
  exact coefficient_mk isCompact_Icc
    (fun p _ => T_smooth.contDiffAt.comp p contDiffAt_snd.fst)
    (fun _ => ⟨fun _ _ => T_period,fun _ _ _ => rfl⟩)

end

/-! ## The four nonleading background fields have an exact factor of inverse period -/

section

open Modulation PhaseLinear CellFourier
variable {Y : ℝ → ℝ → ℂ} {A B δ : ℝ}

open Reconstruction
variable (D : Background Y A B)

open Wiener

def changeCell (Y : ℝ → ℝ → ℂ) (p : CellPoint) := (sample Y p).increment p.1

theorem change_regular : Coefficient (Icc A B) D.δ (changeCell Y) := by
  apply coefficient_mk isCompact_Icc
  · intro p hp
    have h := D.control.base.sample_smooth (p:=p) hp.2
    have s : ContDiffAt ℝ ∞ (@Prod.fst ℝ (ℝ × ℝ × ℝ)) p := contDiffAt_fst
    have c := castC s
    exact (c.mul h.f).prodMk ((h.slope s).prodMk
      ((c.mul h.b).prodMk ((c.mul h.c).prodMk (h.V.add (c.mul h.W)))))
  intro e
  exact (D.cycle.repeats e).comp (fun y => y.increment e)

def start (Y : ℝ → ℝ → ℂ) (a b : ℝ) (N : ℤ) : Section a b :=
  fun _ y => expanded Y (point N y.1 y.2)

def startAxis (Y : ℝ → ℝ → ℂ) (m : Fin 5) (p : CellPoint) := component m (changeCell Y p)

theorem axis_regular (m : Fin 5) : Coefficient (Icc A B) D.δ (startAxis Y m) :=
  applied (fixed_coefficient (component m)) (change_regular D)

theorem axis_factor (Y : ℝ → ℝ → ℂ) {m : Fin 5} (u : m ≠ 0) (p : CellPoint) :
    component m (expanded Y p) = (p.1:ℂ)*startAxis Y m p := by
  have k : component m (frozen (sample Y p).z) = 0 := by
    fin_cases m <;> first | contradiction | rfl
  rw [expanded,Modulation.Scale.split_fields,map_add,k,zero_add,map_smul,Complex.real_smul]
  rfl

end

/-! ## Simultaneous bounds for the fixed coefficients and for the background field -/

section

open Frequency Evolution LongPeriod CellFourier Wiener
variable {a b : ℝ} {N : ℤ} {j r : ℕ} {p q : ℤ → Paths a b}
  {C L J M δ η : ℝ}

variable {f g : Field a b} {P Q : Pair a b} {ρ : ℝ} (n : 0 < N)

open Reconstruction Assembly TwoModes
variable {Y : ℝ → ℝ → ℂ} {A B : ℝ} {D : Background Y A B}
  (S : Solver D N a b j C L J) (i : Column)

open Modulation

variable (m : Fin 5)

variable {K : ℝ}

theorem one_family {ι : Type*} [Fintype ι] {F : ι → CellPoint → ℂ}
    (D : Background Y A B) (h : ∀ i, Coefficient (Icc A B) D.δ (F i)) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i, ∀ {N a b C L J}, Solver D N a b j C L J →
      Weak N j (fixed a b N (F i)) M := by
  choose k g v using fun i => uniform_series (h i) j
  refine ⟨∑ i, k i,Finset.sum_nonneg (fun i _ => g i),?_⟩
  intro i N a b C L J S
  exact (sample_weak S (v i)).raise S.positive
    (Finset.single_le_sum (f:=k) (fun i _ => g i) (Finset.mem_univ i))

include n
theorem start_strong (h : Weak N j (fixed a b N (startAxis Y m)) K)
    (u : m ≠ 0) : Strong N j (project m (start Y a b N)) K := by
  have l := h.total.smul (((N:ℝ)⁻¹:ℝ):ℂ)
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)] at l
  have w : project m (start Y a b N) = diagonal
      ((((N:ℝ)⁻¹:ℝ):ℂ) • sampleField a b N (startAxis Y m)) := by
    funext i y
    exact axis_factor Y u (point N y.1 y.2)
  rw [w]
  exact Coupled.small_diag n l h.nn

theorem start_all (w : ∀ m, Weak N j (fixed a b N (coeffAt Y m)) M)
    (f : ∀ m, Weak N j (fixed a b N (startAxis Y m)) M) :
    Coupled N j (rateOf N m) (project m (start Y a b N)) M := by
  unfold rateOf
  split
  next h =>
    subst m
    exact w 0
  next h => exact start_strong n m (f m) h

end

/-! ## All ten input bounds and the inverse increment with one uniform constant -/

section

open Frequency Evolution LongPeriod CellFourier Wiener
variable {a b : ℝ} {N : ℤ} {j r : ℕ} {p q : ℤ → Paths a b}
  {C L J M δ η : ℝ}

variable {f g : Field a b} {P Q : Pair a b} {ρ : ℝ} (n : 0 < N)

open Reconstruction Assembly TwoModes
variable {Y : ℝ → ℝ → ℂ} {A B : ℝ} {D : Background Y A B}
  (S : Solver D N a b j C L J) (i : Column)

open Modulation

variable (m : Fin 5)

variable {K : ℝ}

structure Bounds (S : Solver D N a b j C L J) (K : ℝ) : Prop where
  one : 1 ≤ K
  fixedPart : ∀ m, Weak N j (fixed a b N (coeffAt Y m)) K
  base : ∀ m, Coupled N j (rateOf N m) (project m (start Y a b N)) K
  operation : ∀ {P M}, Strong N j P M → ∀ m,
    Coupled N j (rateOf N m) (project m (trace S P)) (K*M)

theorem rate_nn (n : 0 < N) (m : Fin 5) : 0 ≤ rateOf N m := by
  unfold rateOf
  split <;> positivity

theorem uniform_bounds (D : Background Y A B) (j : ℕ) (h : 0 ≤ C) (v : 0 ≤ L) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {N a b J} (S : Solver D N a b j C L J), Bounds S K := by
  obtain ⟨E,e,w⟩ := one_family D (coeffAt_regular D) j
  obtain ⟨F,f,u⟩ := one_family D (axis_regular D) j
  obtain ⟨G,g,y⟩ := kernels D j
  let K := 1+E+F+liftCost C L G
  have b₀ := liftCost_nn h v g
  have k : 1 ≤ K := by unfold K; linarith
  refine ⟨K,k,?_⟩
  intro N a b J S
  have r (m) := (w m S).raise S.positive (show E ≤ K by unfold K; linarith)
  have t (m) := (u m S).raise S.positive (show F ≤ K by unfold K; linarith)
  refine ⟨k,r,fun m => start_all S.positive m r t,?_⟩
  intro P M c m
  exact (five_bounds S m h v (fun m i => y m i S) c).enlarge S.positive
    (rate_nn S.positive m) (mul_le_mul_of_nonneg_right (by unfold K; linarith) c.nn)

end

end Orbit

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Orbit.coeffAt_regular
#print axioms MigrationGeometry.Carrier.Orbit.change_regular
#print axioms MigrationGeometry.Carrier.Orbit.axis_factor
#print axioms MigrationGeometry.Carrier.Orbit.one_family
#print axioms MigrationGeometry.Carrier.Orbit.start_all
#print axioms MigrationGeometry.Carrier.Orbit.uniform_bounds
