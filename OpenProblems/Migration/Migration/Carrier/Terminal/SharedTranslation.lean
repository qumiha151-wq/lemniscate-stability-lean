import Migration.Carrier.Terminal.SpatialSlices

/-! # Every spatial derivative of the translation and its difference on the closed slab -/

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

def deltaU (S : Solver W N a b j C L J) (f : Field a b) (r : ℕ) : Field a b :=
  fun y => planeJet N r (solution S f).y y.1 y.2

def normalV (S : Solver W N a b j C L J) (f : Field a b) : Field a b :=
  fun y => (((solution S f).V y.1).v y.2:ℂ)

def combineU (S : Solver W N a b j C L J) (P : Pair a b) (k : Bool) (r : Fin 3) :=
  coordinate S P (.inl (r,false)) k + Complex.I • coordinate S P (.inl (r,true)) k

theorem first_eq : deltaU S (P k) 1 = combineU S P k 0 := by
  funext y
  rw [combineU,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm Complex.I]
  rfl

theorem second_eq : deltaU S (P k) 2 = combineU S P k 1 := by
  funext y
  rw [combineU,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm Complex.I]
  rfl

theorem normal_eq : normalV S (P k) = coordinate S P (.inr (.inr 0)) k := by
  funext y
  rw [normalV,v_value]
  have r (p : ℤ → Paths a b) : scalarTerm N 0 p = p := by
    funext i
    simp [scalarTerm]
  simp only [coordinate,re,pairOut,channel,Orbit.out,Orbit.raw,Orbit.normal,r]
  rfl

theorem slope_eq (f : Field a b) (τ : Icc a b) :
    deriv ((solution S f).U τ) = slice (deltaU S f 1) τ := by
  let Z := solution S f
  rw [Response.U,Reconstruction.derivative Z.le Z.plane (by decide)]
  exact funext fun x => horizontal_at _ x _ _ _ τ

include h c l
theorem combine_bound (r : Fin 3) :
    Cap N j (combineU S P k r) (2*Orbit.price C L*M) := by
  have a (i : Bool) := each_weak k (every_column S (.inl (r,i)) c l h)
  have u := (a false).add ((a true).smul Complex.I)
  rw [Complex.norm_I,one_mul,← two_mul,← mul_assoc] at u
  exact u

theorem first_bound : Cap N j (deltaU S (P k) 1) (2*Orbit.price C L*M) := by
  rw [first_eq]
  exact combine_bound S k c l h 0

theorem second_bound : Cap N j (deltaU S (P k) 2) (2*Orbit.price C L*M) := by
  rw [second_eq]
  exact combine_bound S k c l h 1

theorem normal_bound : Cap N j (normalV S (P k)) (Orbit.price C L*M) := by
  rw [normal_eq]
  exact each_weak k (every_column S _ c l h)

end

/-! ## Controlling the difference of the two horizontal translations without losing a period -/

section
open Frequency Evolution LongPeriod CellFourier Wiener Reconstruction
variable {a b t C L J K M F G : ℝ} {N : ℤ} {j i m : ℕ} {τ : Icc a b}
  {f g : Wiener.Field a b} {p : ℤ → Paths a b}
open Modulation Orbit Release Departure
variable {A B E R : ℝ} {Y : ℝ → ℝ → ℂ} {W : Background Y A B}
  (S : Solver W N a b j C L J) {P : Pair a b} (k : Bool)
  (c : 0 ≤ C) (l : 0 ≤ L) (h : Strong N j P M)

include h c
theorem translation_gap (τ : Icc a b) (x : ℝ) :
    ‖(solution S (P true)).U τ x - (solution S (P false)).U τ x‖ ≤ 2*C*M := by
  have n := S.positive
  have v : Mass N j (P true-P false) M :=
    h.change.enlarge (le_of_eq (by field_simp))
  have q := uniform_plane S τ x (h.total.sub h.base) v c (r:=0) (by decide)
  rw [planar_sub S τ x h.total h.base (by decide)] at q
  rw [Response.U,Response.U,horizontal_at,horizontal_at,mul_assoc]
  exact q

include l
theorem translation_order (τ : Icc a b) :
    Spatial j (deriv ((solution S (P k)).U τ)) (2*Orbit.price C L*M) := by
  rw [slope_eq]
  exact cap_spatial (first_bound S k c l h) τ

def gapCost (C L : ℝ) := max (2*C) (4*Orbit.price C L)

theorem translation_difference (τ : Icc a b) :
    Spatial (j+1) ((solution S (P true)).U τ - (solution S (P false)).U τ)
      (gapCost C L * M) := by
  have u (k : Bool) : Differentiable ℝ ((solution S (P k)).U τ) :=
    ((solution S (P k)).six τ).differentiable (by decide)
  have q := (translation_order S true c l h τ).sub (translation_order S false c l h τ)
  have e : deriv ((solution S (P true)).U τ - (solution S (P false)).U τ) =
      deriv ((solution S (P true)).U τ) - deriv ((solution S (P false)).U τ) :=
    funext fun x => deriv_sub (u true x) (u false x)
  rw [← e] at q
  refine (Spatial.step ((u true).sub (u false)) (translation_gap S c h τ) q).enlarge ?_
  exact max_le (mul_le_mul_of_nonneg_right (le_max_left _ _) h.nn)
    ((show 2*Orbit.price C L*M + 2*Orbit.price C L*M = 4*Orbit.price C L*M by ring).trans_le
      (mul_le_mul_of_nonneg_right (le_max_right _ _) h.nn))

end

end Terminal

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Terminal.slope_eq
#print axioms MigrationGeometry.Carrier.Terminal.first_bound
#print axioms MigrationGeometry.Carrier.Terminal.second_bound
#print axioms MigrationGeometry.Carrier.Terminal.normal_bound
#print axioms MigrationGeometry.Carrier.Terminal.translation_gap
#print axioms MigrationGeometry.Carrier.Terminal.translation_order
#print axioms MigrationGeometry.Carrier.Terminal.translation_difference
