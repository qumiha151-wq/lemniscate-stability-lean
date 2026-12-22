import Migration.Carrier.Release.PathExpansion
import Migration.Carrier.Wiener.WienerScalars

/-! # Uniform supremum and integrated bounds independent of the time interval -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Release

section
open Frequency Evolution LongPeriod CellFourier Wiener
variable {a b t A B : ℝ} {N : ℤ} {j : ℕ} {f g : Field a b}

def window (t : ℝ) := (1-t)⁻¹

theorem gap (v : t ≤ 0) : 1 ≤ 1-t := by linarith

theorem window_pos (v : t ≤ 0) : 0 < window t :=
  inv_pos.mpr (zero_lt_one.trans_le (gap v))

theorem window_le (v : t ≤ 0) : window t ≤ 1 :=
  inv_le_one_of_one_le₀ (gap v)

theorem window_d (v : t ≤ 0) : HasDerivAt window (window t^2) t := by
  apply (((hasDerivAt_id' t).const_sub 1).inv (zero_lt_one.trans_le (gap v)).ne').congr_deriv
  simp [window,one_div]

def weightTime (t : ℝ) : ℂ := (window t^2:ℝ)

theorem weight_cont (v : t ≤ 0) : ContinuousAt weightTime t :=
  Complex.continuous_ofReal.continuousAt.comp ((window_d v).continuousAt.pow 2)

theorem weight_size (v : t ≤ 0) : ‖weightTime t‖ ≤ 1 := by
  rw [weightTime,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (window_pos v).le (window_le v)

theorem weight_mass (l : a ≤ b) (v : b ≤ 0) : timeMass a b weightTime ≤ 1 := by
  have c : ContinuousOn window (Icc a b) :=
    fun t p => (window_d (p.2.trans v)).continuousAt.continuousWithinAt
  have s : IntervalIntegrable (fun t => window t ^ 2) volume a b :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le l]; exact c.pow 2)
  have u := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le l c
    (fun t p => window_d (p.2.le.trans v)) s
  simp only [timeMass,weightTime,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),u]
  exact (sub_le_self _ (window_pos (l.trans v)).le).trans (window_le v)

end

/-! ## Simultaneous supremum and time-integrated bounds with no length loss -/

section
open Frequency Evolution LongPeriod CellFourier Wiener
variable {a b t A B : ℝ} {N : ℤ} {j : ℕ} {f g : Field a b}

structure Local (N : ℤ) (j : ℕ) (f : Field a b) (C : ℝ) : Prop where
  sup : Cap N j f C
  integral : Mass N j f C

theorem one_mode (N : ℤ) (j : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Scale a b E) (y : Paths a b) (d : ‖S.out y‖ ≤ A) :
    Wiener.Bound N j S (fun z : Cylinder a b => y z.1) A := by
  let z : ℤ → Paths a b := fun i => if i = 0 then y else 0
  have e : HasSum (fun i => LongPeriod.weight N i ^ j * ‖z i‖) ‖y‖ := by
    refine (hasSum_ite_eq (0:ℤ) ‖y‖).congr_fun ?_
    intro i
    by_cases b : i = 0 <;> simp [z,b,LongPeriod.weight,waveNo]
  refine ⟨z,e.summable,?_,?_⟩
  · funext w
    apply HasSum.tsum_eq
    refine (hasSum_ite_eq (0:ℤ) (y w.1)).congr_fun ?_
    intro i
    by_cases b : i = 0 <;> simp [z,b,waveNo,tone_zero]
  have u : HasSum (fun i => LongPeriod.weight N i ^ j * ‖S.out (z i)‖) ‖S.out y‖ := by
    refine (hasSum_ite_eq (0:ℤ) ‖S.out y‖).congr_fun ?_
    intro i
    by_cases b : i = 0 <;> simp [z,b,LongPeriod.weight,waveNo]
  exact u.tsum_eq.trans_le d

theorem window_bound (l : a ≤ b) (v : b ≤ 0) (N : ℤ) (j : ℕ) :
    Local N j (fun z : Cylinder a b => weightTime z.1) 1 := by
  let y : Paths a b := ⟨fun t => weightTime t,continuous_iff_continuousAt.mpr
    fun t => (weight_cont (t.property.2.trans v)).comp continuousAt_subtype_val⟩
  have p : ‖y‖ ≤ 1 := path_bound zero_le_one fun t => weight_size (t.property.2.trans v)
  have q : ‖incl a b y‖ ≤ 1 :=
    (incl_norm_of_eq l (g:=weightTime) (f:=y) (fun _ => rfl)).trans_le (weight_mass l v)
  exact ⟨one_mode N j (supScale a b) y p,one_mode N j (massScale a b) y q⟩

theorem Local.mul (p : Cap N j f A) (q : Local N j g B) : Local N j (f*g) (A*B) :=
  ⟨p.mul q.sup,p.localize q.integral⟩

theorem Local.smul (p : Local N j f A) (d : ℂ) : Local N j (d • f) (‖d‖*A) :=
  ⟨p.sup.smul d,p.integral.smul d⟩

theorem Local.enlarge (p : Local N j f A) (v : A ≤ B) : Local N j f B :=
  ⟨p.sup.enlarge v,p.integral.enlarge v⟩

end

/-! ## Uniform physical bounds for every compactly parametrized localized profile -/

section
open Frequency Evolution LongPeriod CellFourier
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P}
  {F : P × ℝ × ℝ → ℂ} {p : P} {x y : ℝ} {a b : ℝ} {N : ℤ} {j k : ℕ}
namespace Family
variable (h : Family K F) (c : IsCompact K) (u : p ∈ K)

open Wiener

include h c in
theorem localized (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : ℝ}, a ≤ b → b ≤ 0 →
      ∀ (γ : C(Icc a b,K)) {N : ℤ}, 0 < N →
      ∀ (d : ℂ) (f : Field a b), (∀ z : Cylinder a b,
        f z = d * (F (γ z.1,(N:ℝ)⁻¹*z.2,z.2) * weightTime z.1)) →
        Local N j f (‖d‖*C) := by
  obtain ⟨C,e,v⟩ := h.uniform c j
  refine ⟨C,e,?_⟩
  intro a b l u γ N n d f r
  let g := fun t x => F (γ (Set.projIcc a b l t),(N:ℝ)⁻¹*x,x)
  obtain ⟨p,q⟩ := v γ n g (by intro τ x; simp [g])
  have w := (Local.mul (Wiener.Bound.expansion q) (window_bound l u N j)).smul d
  rw [mul_one] at w
  refine (show f = _ from ?_) ▸ w
  funext z
  simp [r z,g]

end Family

end

end Release

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Release.window_d
#print axioms MigrationGeometry.Carrier.Release.weight_mass
#print axioms MigrationGeometry.Carrier.Release.window_bound
#print axioms MigrationGeometry.Carrier.Release.Local.mul
#print axioms MigrationGeometry.Carrier.Release.Family.localized
