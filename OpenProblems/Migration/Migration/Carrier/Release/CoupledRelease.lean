import Migration.Carrier.Release.PhysicalEstimates

/-! # Uniform admissibility of the localized perturbation in the coupled solver -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Release

section
open Departure Modulation Evolution Wiener
variable {Y : ℝ → ℝ → ℂ} {A B a b t r δ : ℝ} {N : ℤ} {j : ℕ}
  (D : Branch) (d : RegularOn Y (Icc A B)) (w : Modulation.Cyclic Y)
  {F : Room → ℂ} (h : Pattern (Icc A B) δ F)
variable (g : Range A B a b N δ r) {x : ℝ}

variable (c : Control Y (Icc A B) δ)

open Orbit Reconstruction
variable {K M L C J : ℝ} {W : Background Y A B}
  (S : Solver W N a b j C L J) {H : ℝ → ℝ → ℂ} {f : Field a b}

def onlyTotal (f : Field a b) : Pair a b
  | false => 0
  | true => f

def perturb (H : ℝ → ℝ → ℂ) : Orbit.Section a b
  | false => 0
  | true => fun y => fields H y.1 y.2

theorem perturb_zero (H : ℝ → ℝ → ℂ) : Realizes (perturb (a:=a) (b:=b) H) 0 false :=
  no_layer false

theorem perturb_true (H : ℝ → ℝ → ℂ) : Realizes (perturb (a:=a) (b:=b) H) H true :=
  fun _ _ _ => rfl

theorem only_strong (n : 0 < N) (u : Local N j f K) :
    Strong N j (onlyTotal f) K := by
  have l := u.sup.nn
  have v : changeAt (onlyTotal f) = f := by simp only [changeAt,onlyTotal,sub_zero]
  refine ⟨(Wiener.Bound.zero N j _).enlarge (by positivity),u.sup,?_⟩
  rw [v,mul_inv_cancel₀ (show (N:ℝ) ≠ 0 by positivity),one_mul]
  exact u.integral

theorem only_coupled (n : 0 < N) (u : Local N j f K) (m : Fin 5) :
    Coupled N j (rateOf N m) (onlyTotal f) K := by
  unfold rateOf
  split
  · exact (only_strong n u).strong_weak n
  exact only_strong n u

theorem project_perturb (m : Fin 5) (H : ℝ → ℝ → ℂ) :
    project m (perturb (a:=a) (b:=b) H) =
      onlyTotal (fun y => component m (fields H y.1 y.2)) := by
  funext i y
  cases i
  · exact map_zero _
  rfl

theorem error_perturb (Y H : ℝ → ℝ → ℂ) (a b : ℝ) (N : ℤ) :
    error Y N (start Y a b N + perturb H) =
      error Y N (start Y a b N) + onlyTotal (gain Y H N) := by
  funext i y
  cases i
  · simp only [Orbit.error,Orbit.input,Pi.add_apply,perturb,onlyTotal,Pi.zero_apply,add_zero]
  change (Wiener.Polynomial.evaluate Y (CellFourier.point N y.1 y.2)
    (expanded Y (CellFourier.point N y.1 y.2) + fields H y.1 y.2) : ℂ) =
    (Wiener.Polynomial.evaluate Y (CellFourier.point N y.1 y.2)
      (expanded Y (CellFourier.point N y.1 y.2)) : ℂ) + gain (a:=a) (b:=b) Y H N y
  simp only [gain,add_sub_cancel]

end

/-! ## All five components of the added motion in the coupled field space -/

section
open Departure Modulation Evolution Wiener
variable {Y : ℝ → ℝ → ℂ} {A B a b t r δ : ℝ} {N : ℤ} {j : ℕ}
  (D : Branch) (d : RegularOn Y (Icc A B)) (w : Modulation.Cyclic Y)
  {F : Room → ℂ} (h : Pattern (Icc A B) δ F)
variable (g : Range A B a b N δ r) {x : ℝ}

variable (c : Control Y (Icc A B) δ)

open Orbit Reconstruction
variable {K M L C J : ℝ} {W : Background Y A B}
  (S : Solver W N a b j C L J) {H : ℝ → ℝ → ℂ} {f : Field a b}

theorem component_scaled (m : Fin 5) (z : ℂ) (u : Fields) :
    component m (z • u) = z * (component m u) := by fin_cases m <;> rfl

include h in
theorem Pattern.component (m : Fin 5) :
    Pattern (Icc A B) δ (fun q => Orbit.component m (jetFields F q)) := by
  have u := h.fields
  exact ⟨fun q v => (Orbit.component m).contDiff.contDiffAt.comp q (u.reg q v),
    fun q => congrArg _ (u.fast q),fun q => congrArg _ (u.slow q)⟩

include h g in
theorem project_trace (m : Fin 5) :
    project m (perturb (a:=a) (b:=b) (trace (N:ℝ)⁻¹ r F)) =
      onlyTotal (read (trace (N:ℝ)⁻¹ r (fun q => component m (jetFields F q)))) := by
  rw [project_perturb]
  apply congrArg onlyTotal
  funext y
  rw [trace_fields h g y.1.property,component_scaled]
  rfl

include h in
theorem Pattern.layer_bound (j : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ {a b N r}, Range A B a b N δ r →
      layer N j (perturb (a:=a) (b:=b) (trace (N:ℝ)⁻¹ r F)) (r^2*C) := by
  choose K k bnd using fun m => (h.component m).localized j
  refine ⟨∑ m, K m,Finset.sum_nonneg (fun m _ => k m),?_⟩
  intro a b N r u m
  rw [project_trace h u]
  have v : K m ≤ ∑ i, K i := Finset.single_le_sum (fun i _ => k i) (Finset.mem_univ m)
  exact only_coupled u.n ((bnd m u).enlarge (mul_le_mul_of_nonneg_left v (sq_nonneg _))) m

include d w in
theorem release_layer (δ : ℝ) (j : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ {a b N r}, Range A B a b N δ r →
      layer N j (perturb (a:=a) (b:=b) (release D Y (N:ℝ)⁻¹ r)) (r^2*C) :=
  (height_pattern D d w δ).layer_bound j

end

/-! ## The moving background and the release share one forcing radius -/

section
open Departure Modulation Evolution Wiener
variable {Y : ℝ → ℝ → ℂ} {A B a b t r δ : ℝ} {N : ℤ} {j : ℕ}
  (D : Branch) (d : RegularOn Y (Icc A B)) (w : Modulation.Cyclic Y)
  {F : Room → ℂ} (h : Pattern (Icc A B) δ F)
variable (g : Range A B a b N δ r) {x : ℝ}

variable (c : Control Y (Icc A B) δ)

open Orbit Reconstruction
variable {K M L C J : ℝ} {W : Background Y A B}
  (S : Solver W N a b j C L J) {H : ℝ → ℝ → ℂ} {f : Field a b}

include S in
theorem setup (v : |r| ≤ 1/4) (u : b ≤ 0) : Range A B a b N W.δ r :=
  ⟨S.positive,S.small,v,u,S.clock.clock⟩

theorem amplitude_radius {K δ : ℝ} (k : 0 ≤ K) (d : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {r : ℝ}, r^2 ≤ η → |r| ≤ 1/4 ∧ r^2 ≤ 1 ∧ r^2*K ≤ δ := by
  refine ⟨min (1/16) (δ/(K+1)),by positivity,?_⟩
  intro r l
  have h := le_min_iff.mp l
  have m := (le_div_iff₀ (show 0 < K+1 by positivity)).mp h.2
  exact ⟨abs_le.mpr ⟨by nlinarith [h.1],by nlinarith [h.1]⟩,
    h.1.trans (by norm_num),by nlinarith [sq_nonneg r]⟩

theorem release_inputs (W : Background Y A B) (j : ℕ) {δ : ℝ} (v : 0 < δ) :
    ∃ η L, 0 < η ∧ 0 ≤ L ∧ ∀ {N a b C R J} (_S : Solver W N a b j C R J), b ≤ 0 →
      ∀ {r}, r^2 ≤ η →
      let H := release D Y (N:ℝ)⁻¹ r
      Range A B a b N W.δ r ∧ layer N j (perturb (a:=a) (b:=b) H) δ ∧
      Strong N j (onlyTotal (gain (a:=a) (b:=b) Y H N)) (L*(N:ℝ)⁻¹) := by
  obtain ⟨K,k,m⟩ := release_layer D W.control.base W.cycle W.δ j
  obtain ⟨L,l,o⟩ := gain_bound D W.cycle W.control j
  obtain ⟨η,f,e⟩ := amplitude_radius k v
  refine ⟨η,L,f,l,?_⟩
  intro N a b C R J S t r p H
  obtain ⟨i,u,z⟩ := e p
  have n := S.positive
  have w := setup S i t
  exact ⟨w,fun m' => (m w m').enlarge n (rate_nn n m') z,
    (only_strong n (o w)).grow n
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left l u) (by positivity))⟩

end

end Release

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Release.only_strong
#print axioms MigrationGeometry.Carrier.Release.error_perturb
#print axioms MigrationGeometry.Carrier.Release.project_trace
#print axioms MigrationGeometry.Carrier.Release.release_layer
#print axioms MigrationGeometry.Carrier.Release.release_inputs
