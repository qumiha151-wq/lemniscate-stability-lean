import Migration.Carrier.Comparison.GeometricError

/-! # Transfer and differentiation of a fixed trace without loss of period -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Comparison

section
open Modulation Release Reconstruction
variable {X Z Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {t x s e g : ℝ}
  {z a b c v ζ : ℂ} {p : Fields}

variable (h : Phase γ) (w : Forward Z) {y : ℝ} {q : Site}

open Evolution Wiener
variable {S t₀ t₁ K M δ : ℝ} {N : ℤ} {j : ℕ}


open Frequency LongPeriod CellFourier Terminal
variable {f : Wiener.Field t₀ t₁} {u v : ℝ → ℂ} {i : ℕ}

structure Static (N : ℤ) (j : ℕ) (u : ℝ → ℂ) (K : ℝ) : Prop where
  cap : ∀ {a b}, Cap N j (fun y : Cylinder a b => u y.2) K

theorem trace_cap (h : Cap N j f K) (τ : Icc t₀ t₁) :
    Static N j (Terminal.slice f τ) K := by
  obtain ⟨p,s,rfl,e⟩ := h
  constructor
  intro a b
  let q : ℤ → Paths a b := fun i => ContinuousMap.const _ (p i τ)
  have l (i : ℤ) : ‖q i‖ ≤ ‖p i‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun _ => ContinuousMap.norm_coe_le_norm (p i) τ
  have m (i : ℤ) : LongPeriod.weight N i ^ j * ‖q i‖ ≤
      LongPeriod.weight N i ^ j * ‖p i‖ :=
    mul_le_mul_of_nonneg_left (l i) (pow_nonneg ((long_weight N).nn _) _)
  have d : OrderSum (LongPeriod.weight N) j q := Summable.of_nonneg_of_le
    (fun _ => mul_nonneg (pow_nonneg ((long_weight N).nn _) _) (norm_nonneg _)) m s
  exact ⟨q,d,rfl,(d.tsum_le_tsum m s).trans e⟩

theorem lower_cap (h : Cap N j f K) (l : i ≤ j) : Cap N i f K := by
  obtain ⟨p,s,rfl,e⟩ := h
  have c (n : ℤ) : LongPeriod.weight N n ^ i * ‖p n‖ ≤
      LongPeriod.weight N n ^ j * ‖p n‖ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (weight_one N n) l) (norm_nonneg _)
  have d : OrderSum (LongPeriod.weight N) i p := Summable.of_nonneg_of_le
    (fun _ => mul_nonneg (pow_nonneg ((long_weight N).nn _) _) (norm_nonneg _)) c s
  exact ⟨p,d,rfl,(d.tsum_le_tsum c s).trans e⟩

theorem Static.derivative (h : Static N (j+1) u K) : Static N j (deriv u) K := by
  constructor
  intro a b
  obtain ⟨g,s,e⟩ := slice_step (h.cap (a:=a) (b:=b))
  have w : (fun y : Cylinder a b => deriv u y.2) = g :=
    funext fun y => (e y.1 y.2).deriv
  rwa [w]

theorem Static.lower (h : Static N j u K) (l : i ≤ j) : Static N i u K :=
  ⟨fun {_ _} => lower_cap h.cap l⟩

end

/-! ## Static sums, differences and derivatives at the joining time -/

section
open Modulation Release Reconstruction
variable {X Z Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {t x s e g : ℝ}
  {z a b c v ζ : ℂ} {p : Fields}

variable (h : Phase γ) (w : Forward Z) {y : ℝ} {q : Site}

open Evolution Wiener
variable {S t₀ t₁ K M δ : ℝ} {N : ℤ} {j : ℕ}


open Frequency LongPeriod CellFourier Terminal
variable {f : Wiener.Field t₀ t₁} {u v : ℝ → ℂ} {i : ℕ}

theorem Static.add (h : Static N j u K) (d : Static N j v M) :
    Static N j (u+v) (K+M) := ⟨fun {a b} => (h.cap (a:=a) (b:=b)).add d.cap⟩

theorem Static.sub (h : Static N j u K) (d : Static N j v M) :
    Static N j (u-v) (K+M) := ⟨fun {a b} => (h.cap (a:=a) (b:=b)).sub d.cap⟩

theorem Static.enlarge (h : Static N j u K) (l : K ≤ M) : Static N j u M :=
  ⟨fun {a b} => (h.cap (a:=a) (b:=b)).enlarge l⟩

theorem Static.spatial (h : Static N j u K) : Spatial j u K :=
  cap_spatial (h.cap (a:=0) (b:=0)) ⟨0,left_mem_Icc.mpr le_rfl⟩

theorem Static.diff (h : Static N (j+1) u K) : Differentiable ℝ u :=
  h.spatial.smooth.differentiable (by simp)

theorem Static.slope_add (h : Static N (j+1) u K)
    (d : Differentiable ℝ v) (w : Static N j (deriv v) M) :
    Static N j (deriv (u+v)) (K+M) := by
  rw [show deriv (u+v) = deriv u + deriv v from
    funext fun x => deriv_add (h.diff x) (d x)]
  exact h.derivative.add w

theorem Static.higher (h : Static N (i+j) u K) :
    Static N j (iteratedDeriv i u) K := by
  induction i generalizing u with
  | zero => rw [zero_add] at h; rw [iteratedDeriv_zero]; exact h
  | succ i ih =>
    rw [Nat.succ_add] at h
    rw [iteratedDeriv_succ']
    exact ih h.derivative

end

end Comparison

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Comparison.trace_cap
#print axioms MigrationGeometry.Carrier.Comparison.Static.derivative
#print axioms MigrationGeometry.Carrier.Comparison.Static.lower
#print axioms MigrationGeometry.Carrier.Comparison.Static.spatial
#print axioms MigrationGeometry.Carrier.Comparison.Static.slope_add
#print axioms MigrationGeometry.Carrier.Comparison.Static.higher
