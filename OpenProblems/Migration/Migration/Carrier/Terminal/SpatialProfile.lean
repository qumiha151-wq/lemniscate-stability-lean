import Migration.Carrier.Terminal.SharedTranslation

/-! # Spatial expansion to arbitrary prescribed order on the closed slab -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Terminal

section
open Frequency Evolution LongPeriod CellFourier Wiener Reconstruction
variable {a b t C L J K M F G : ℝ} {N : ℤ} {j i m : ℕ} {τ : Icc a b}
  {f g : Wiener.Field a b} {p : ℤ → Paths a b}
open Modulation Orbit Release Departure
variable {A B E R : ℝ} {Y : ℝ → ℝ → ℂ} {W : Background Y A B}
  (S : Solver W N a b j C L J) {P : Pair a b} (k : Bool)
  (c : 0 ≤ C) (l : 0 ≤ L) (h : Strong N j P M)

def factorAt (Y : ℝ → ℝ → ℂ) : Fin 4 → CellPoint → ℂ
  | 0 => fun p => Modulation.P p.2.1 / (drift:ℂ)
  | 1 => fun p => Modulation.Q p.2.1 / (drift:ℂ)
  | 2 => fun p => (Modulation.sample Y p).z * Carrier.N p.2.1
  | 3 => fun p => Modulation.Q p.2.1 * (Modulation.sample Y p).a

theorem position_coefficient (W : Background Y A B) (i : Fin 4) :
    Coefficient (Icc A B) W.δ (factorAt Y i) := by
  apply coefficient_mk isCompact_Icc
  · intro p hp
    have s := W.control.base.sample_smooth (p:=p) hp.2
    have e : ContDiffAt ℝ ∞ (fun p : CellPoint => p.2.1) p := contDiffAt_snd.fst
    fin_cases i
    · exact (P_smooth.contDiffAt.comp p e).div_const _
    · exact (Q_smooth.contDiffAt.comp p e).div_const _
    · exact s.z.mul (contDiffAt_const.mul (T_smooth.contDiffAt.comp p e))
    exact (Q_smooth.contDiffAt.comp p e).mul s.a
  intro e
  constructor
  · intro t v x
    have m : Modulation.sample Y (e,x+2*π,t,v) = Modulation.sample Y (e,x,t,v) :=
      sample_fast Y e t v x
    fin_cases i <;> simp [factorAt,Carrier.N,P_period x,Q_period x,T_period x,m]
  intro x t v
  have m : Modulation.sample Y (e,x,t,v+2*π) = Modulation.sample Y (e,x,t,v) :=
    W.cycle.sample_slow e x t v
  fin_cases i <;> simp [factorAt,m]

def multiplier (Y : ℝ → ℝ → ℂ) (a b : ℝ) (N : ℤ) (i : Fin 4) :=
  sampleField a b N (factorAt Y i)

def Coefficients (Y : ℝ → ℝ → ℂ) (N : ℤ) (a b : ℝ) (j : ℕ) (K : ℝ) :=
  ∀ i, Cap N j (multiplier Y a b N i) K

theorem uniform_position (W : Background Y A B) (j : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {N a b C L J}, Solver W N a b j C L J →
      Coefficients Y N a b j K := by
  obtain ⟨K,l,m⟩ := one_family W (position_coefficient W) j
  exact ⟨K,l,fun S i => (m i S).total⟩

end

/-! ## An exact spatial formula for the remainder after removing the planar translation -/

section
open Frequency Evolution LongPeriod CellFourier Wiener Reconstruction
variable {a b t C L J K M F G : ℝ} {N : ℤ} {j i m : ℕ} {τ : Icc a b}
  {f g : Wiener.Field a b} {p : ℤ → Paths a b}
open Modulation Orbit Release Departure
variable {A B E R : ℝ} {Y : ℝ → ℝ → ℂ} {W : Background Y A B}
  (S : Solver W N a b j C L J) {P : Pair a b} (k : Bool)
  (c : 0 ≤ C) (l : 0 ≤ L) (h : Strong N j P M)
variable (z : Coefficients Y N a b j K)

def excess (S : Solver W N a b j C L J) (f : Field a b) : Field a b :=
  multiplier Y a b N 0 * deltaU S f 1 -
    multiplier Y a b N 1 * deltaU S f 2 + multiplier Y a b N 2 * normalV S f

theorem excess_eq (f : Field a b) (τ : Icc a b) :
    Orbit.shift S f τ = (solution S f).U τ + slice (excess S f) τ := by
  funext x
  rw [physical_lift,Pi.add_apply,Response.U,horizontal_at]
  simp only [slice,excess,placedJet,multiplier,sampleField,factorAt,Pi.add_apply,Pi.sub_apply,
    Pi.mul_apply,deltaU,normalV,point,mul_assoc]
  abel

def omitted (Y : ℝ → ℝ → ℂ) (a b : ℝ) (N : ℤ) : Field a b :=
  (-(((N:ℝ)⁻¹:ℝ):ℂ)) • multiplier Y a b N 3

theorem omitted_eq (Y : ℝ → ℝ → ℂ) (N : ℤ) (τ : Icc a b) :
    track Y (N:ℝ)⁻¹ τ - pose Y N τ = slice (omitted Y a b N) τ := by
  funext x
  rw [Pi.sub_apply,pose_eq,mul_assoc]
  rfl

include z in
theorem omitted_bound (n : 0 < N) :
    Cap N j (omitted Y a b N) (K*(N:ℝ)⁻¹) := by
  have t := (z 3).smul (-(((N:ℝ)⁻¹:ℝ):ℂ))
  rw [norm_neg,Complex.norm_real,Real.norm_of_nonneg (by positivity),mul_comm] at t
  exact t

def extraCost (K C L : ℝ) := 5*K*Orbit.price C L

include c l z h in
theorem excess_bound : Cap N j (excess S (P k)) (extraCost K C L*M) := by
  have a := (z 0).mul (first_bound S k c l h)
  have b := (z 1).mul (second_bound S k c l h)
  have d := (z 2).mul (normal_bound S k c l h)
  exact ((a.sub b).add d).enlarge (le_of_eq (by unfold extraCost; ring))

end

/-! ## The microscopic expansion to full spatial order on the closed slab -/

section
open Frequency Evolution LongPeriod CellFourier Wiener Reconstruction
variable {a b t C L J K M F G : ℝ} {N : ℤ} {j i m : ℕ} {τ : Icc a b}
  {f g : Wiener.Field a b} {p : ℤ → Paths a b}
open Modulation Orbit Release Departure
variable {A B E R : ℝ} {Y : ℝ → ℝ → ℂ} {W : Background Y A B}
  (S : Solver W N a b j C L J) {P : Pair a b} (k : Bool)
  (c : 0 ≤ C) (l : 0 ≤ L) (h : Strong N j P (M*(N:ℝ)⁻¹))
variable (z : Coefficients Y N a b j K)
variable (V : ℝ → ℝ → ℂ)

def fullCost (K C L M : ℝ) := K + extraCost K C L*M + gapCost C L*M

theorem fullCost_nn (d : 0 ≤ K) (c : 0 ≤ C) (l : 0 ≤ L) (m : 0 ≤ M) :
    0 ≤ fullCost K C L M := by
  have v := price_nn c l
  unfold fullCost extraCost gapCost
  positivity

include c l z h in
theorem spatial_profile (τ : Icc a b) :
    let U := (solution S (P false)).U
    let X := curve S V (P true)
    Spatial j (X τ - (pose Y N τ + V τ + U τ)) (fullCost K C L M * (N:ℝ)⁻¹) := by
  intro U X
  have u := cap_spatial (omitted_bound z S.positive) τ
  have v := cap_spatial (excess_bound S true c l h z) τ
  have w := (translation_difference S c l h τ).lower (Nat.le_succ j)
  have a : X τ - (pose Y N τ + V τ + U τ) =
      slice (omitted Y a b N) τ + slice (excess S (P true)) τ +
        ((solution S (P true)).U τ - U τ) := by
    unfold X curve
    rw [Pi.add_apply,Pi.add_apply,excess_eq,← omitted_eq]
    abel
  rw [a]
  exact ((u.add v).add w).enlarge (le_of_eq (by unfold fullCost; ring))

end

end Terminal

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Terminal.position_coefficient
#print axioms MigrationGeometry.Carrier.Terminal.uniform_position
#print axioms MigrationGeometry.Carrier.Terminal.excess_eq
#print axioms MigrationGeometry.Carrier.Terminal.omitted_bound
#print axioms MigrationGeometry.Carrier.Terminal.excess_bound
#print axioms MigrationGeometry.Carrier.Terminal.spatial_profile
