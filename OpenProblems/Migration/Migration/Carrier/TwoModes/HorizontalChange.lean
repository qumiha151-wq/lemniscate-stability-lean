import Migration.Carrier.TwoModes.TranslationSolver

/-! # One weighted bound for both commutators of the horizontal equation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TwoModes

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

open Macro LongPeriod
variable {N R : ℤ} {η : ℝ} {M : ℤ → ℝ}

def bandSize (N : ℤ) (i : Slot) := weight N i.2

theorem band_one (N : ℤ) (i : Slot) : 1 ≤ bandSize N i := weight_one _ _

theorem band_pos (N : ℤ) (i : Slot) : 0 < bandSize N i := weight_pos _ _

def step (R : ℤ) (k : ℕ) (p i : Slot) := taper R k p.2 - taper R k i.2

theorem commutes (s : Scales N R η) (h : j ≤ k) (e : Majorant k M) :
    Transfer (fun _ => 1) (fun i => bandSize N i ^ j)
      (fun p i => |step R k p i| * M (i.2-p.2)) (2*mom M k * (k * η)) := by
  have u (p i : Slot) : 0 ≤ |step R k p i| * M (i.2-p.2) := mul_nonneg (abs_nonneg _) (e.nn _)
  have c (p : Slot) := slot_column
    (fun i => mul_nonneg (pow_pos (band_pos N i) j).le (u p i)) p e (B:=k*η)
    (fun i => by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (s.commutator h i.2 p.2) (e.nn _)).trans_eq (by ring))
  refine ⟨u,fun i => one_le_pow₀ (band_one N i),fun p => (c p).1,fun p => ?_⟩
  rw [mul_one]
  exact (c p).2

end

/-! ## The total remainder after applying a single taper to all rows -/

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

open Macro LongPeriod
variable {N R : ℤ} {η : ℝ} {M : ℤ → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : Slot → ℝ} {y : Slot → E} {P : Slot → Slot → E}

def cut (R : ℤ) (k : ℕ) (y : Slot → E) (i : Slot) := (taper R k i.2:ℂ) • y i

def rem (R : ℤ) (k : ℕ) (P : Slot → Slot → E) (i : Slot) :=
  ∑' p, (step R k p i:ℂ) • P i p

theorem rem_bound [CompleteSpace E] (s : Scales N R η) (h : j ≤ k) (e : Majorant k M)
    (u : ∀ p, 0 ≤ f p) (t : Summable f)
    (v : ∀ i p, ‖P i p‖ ≤ M (i.2-p.2) * f p) :
    (∀ i, HasSum (fun p => (step R k p i:ℂ) • P i p) (rem R k P i)) ∧
    OrderSum (bandSize N) j (rem R k P) ∧
    orderNorm (bandSize N) j (rem R k P) ≤ 2*mom M k * (k * η) * ∑' p, f p := by
  have q := (commutes s h e).apply u (by simpa only [one_mul] using t)
    (fun p i => (step R k p i:ℂ) • P i p) (fun p i => by
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
      exact mul_le_mul_of_nonneg_left (v i p) (abs_nonneg _))
  simp only [one_mul] at q
  exact ⟨fun i => (q.1 i).hasSum,q.2⟩

theorem rem_row {i : Slot} (u : HasSum (P i) (y i))
    (v : HasSum (fun p => (step R k p i:ℂ) • P i p) (rem R k P i)) :
    HasSum (fun p => (taper R k p.2:ℂ) • P i p) (cut R k y i + rem R k P i) := by
  apply ((u.const_smul (taper R k i.2:ℂ)).add v).congr_fun
  intro p
  rw [step,Complex.ofReal_sub,sub_smul,add_sub_cancel]

end

/-! ## A single summable majorant for the input and second-order operator -/

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

open Macro MovingFrame PhaseLinear
variable {A B a b σ K : ℝ} {H : Tangent}
  (g : Dilation A B a b σ) (L : PhaseLinear.Source H A B) (G : Solver H.system A B)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Scale a b E} (V : Times S)

variable {f u : DataSum E} {y : Slot → Paths a b} {z : Slot → E}

open LongPeriod
variable {N R : ℤ} {η : ℝ} {M : ℤ → ℝ}

theorem block_coefficient (P : Mat) (r : ℕ) (A B : ℝ) (k : ℕ) (h : r ≤ 2) :
    ∃ M, Majorant k M ∧ ∀ i p, ‖MovingFrame.block A B r P i p‖ ≤ M (i.2-p.2) * size p^2 := by
  obtain ⟨M,u,v⟩ := four_entries P A B k
  refine ⟨M,u,fun i p => ?_⟩
  rw [MovingFrame.block,norm_smul,norm_pow,mul_comm]
  exact mul_le_mul (v _ _ _) ((pow_le_pow_left₀ (norm_nonneg _) (diff_bound p.2) r).trans
    (pow_le_pow_right₀ (size_one p) h)) (pow_nonneg (norm_nonneg _) r) (u.nn _)

def Dominates (H : Tangent) (A B : ℝ) (M : ℤ → ℝ) :=
  (∀ i p, ‖sourceEntry H A B i p‖ ≤ M (i.2-p.2)) ∧
    ∀ i p, ‖H.system.coeff A B i p‖ ≤ M (i.2-p.2) * size p^2

theorem common_majorant (H : Tangent) (A B : ℝ) (k : ℕ) :
    ∃ M, Majorant k M ∧ Dominates H A B M := by
  obtain ⟨U,u,r⟩ := four_entries H.multiply.mat A B k
  obtain ⟨V,v,s⟩ := block_coefficient H.system.A 2 A B k le_rfl
  obtain ⟨W,w,t⟩ := block_coefficient H.system.B 1 A B k (by decide)
  obtain ⟨T,c,z⟩ := block_coefficient H.system.C 0 A B k (by decide)
  let d := add_major (add_major v w) c
  refine ⟨_,add_major u d,fun i p => ?_,fun i p => ?_⟩
  · rw [sourceEntry,MovingFrame.block,pow_zero,one_smul]
    exact (r _ _ _).trans (le_add_of_nonneg_right (d.nn _))
  rw [MovingFrame.System.coeff]
  apply (norm_add_le ..).trans
  apply (add_le_add ((norm_add_le ..).trans (add_le_add (s i p) (t i p))) (z i p)).trans
  rw [← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (u.nn _)) (sq_nonneg _)

end

/-! ## A summable majorant for the full normalized row equation -/

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

open Macro MovingFrame PhaseLinear
variable {A B a b σ K : ℝ} {H : Tangent}
  (g : Dilation A B a b σ) (L : PhaseLinear.Source H A B) (G : Solver H.system A B)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Scale a b E} (V : Times S)

variable {f u : DataSum E} {y : Slot → Paths a b} {z : Slot → E}

open LongPeriod
variable {N R : ℤ} {η : ℝ} {M : ℤ → ℝ}

def sourceSize (f : DataSum E) (w : Slot → E) (i : Slot) :=
  ‖get i f‖ + size i^2 * ‖w i‖

theorem source_nn (f : DataSum E) (w : Slot → E) (i : Slot) :
    0 ≤ sourceSize f w i := add_nonneg (norm_nonneg _) (mul_nonneg (sq_nonneg _) (norm_nonneg _))

theorem source_total (f : DataSum E) {w : Slot → E} (s : OrderSum size 2 w) :
    HasSum (sourceSize f w) (‖f‖ + orderNorm size 2 w) :=
  (data_size f).add s.hasSum

theorem entry_cost (h : Dominates H A B M) (f : DataSum E) (w : Slot → E) (i p : Slot) :
    ‖responseEntry g V H (fun j => get j f) w i p‖ ≤
      M (i.2-p.2) * sourceSize f w p := by
  unfold responseEntry
  apply (norm_add_le ..).trans
  rw [sourceSize,mul_add,← mul_assoc _ (size p ^ 2)]
  refine add_le_add ((V.bound ..).trans ?_) ((V.bound ..).trans ?_)
  · rw [g.path_norm]
    exact mul_le_mul_of_nonneg_right (h.1 i p) (norm_nonneg _)
  rw [g.path_norm]
  exact mul_le_mul_of_nonneg_right (h.2 i p) (norm_nonneg _)

theorem cut_entry (R : ℤ) (k : ℕ) (H : Tangent) (f w : Slot → E) (i p : Slot) :
    responseEntry g V H (cut R k f) (cut R k w) i p =
      (taper R k p.2:ℂ) • responseEntry g V H f w i p := by
  simp only [responseEntry,cut,map_smul,smul_add]

end

/-! ## Recover the tapered source up to a single controlled matrix commutator -/

section

open Frequency Evolution Center
variable {m n l : ℤ} {j k : ℕ}

open Macro MovingFrame PhaseLinear
variable {A B a b σ K : ℝ} {H : Tangent}
  (g : Dilation A B a b σ) (L : PhaseLinear.Source H A B) (G : Solver H.system A B)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Scale a b E} (V : Times S)

variable {f u : DataSum E} {y : Slot → Paths a b} {z : Slot → E}

open LongPeriod
variable {N R : ℤ} {η : ℝ} {M : ℤ → ℝ}

def difference (R : ℤ) (k : ℕ) (H : Tangent) (f : DataSum E) (y : Slot → Paths a b) :=
  rem R k (responseEntry g V H (fun j => get j f) (S.out ∘ y))

variable [CompleteSpace E]

theorem error_estimate (s : Scales N R η) (d : j ≤ k) (e : Majorant k M)
    (h : Dominates H A B M) (a : Solves g V H f y z K) :
    (∀ i, HasSum (responseEntry g V H (cut R k (fun p => get p f))
      (S.out ∘ cut R k y) i) (cut R k z i + difference g V R k H f y i)) ∧
    OrderSum (bandSize N) j (difference g V R k H f y) ∧
    orderNorm (bandSize N) j (difference g V R k H f y) ≤
      2*mom M k * (k*η) * (‖f‖ + K) := by
  have q := source_total f a.order
  obtain ⟨r,t,w⟩ := rem_bound s d e (source_nn f _) q.summable
    (entry_cost g V h f (S.out ∘ y))
  refine ⟨fun i => ?_,t,w.trans ?_⟩
  · have m : S.out ∘ cut R k y = cut R k (S.out ∘ y) := by
      funext p
      simp only [Function.comp_apply,cut,map_smul]
    rw [m]
    exact (rem_row (a.rows i) (r i)).congr_fun (fun _ => cut_entry ..)
  rw [q.tsum_eq]
  have m : 0 ≤ mom M k := tsum_nonneg (fun i => mul_nonneg (pow_pos (wt_pos i) _).le (e.nn i))
  have p := s.positive
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl ((le_add_of_nonneg_left
      (norm_nn (fun i => (size_pos i).le) 0 z)).trans a.bound)) (by positivity)

end

end TwoModes

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TwoModes.commutes
#print axioms MigrationGeometry.Carrier.TwoModes.rem_bound
#print axioms MigrationGeometry.Carrier.TwoModes.rem_row
#print axioms MigrationGeometry.Carrier.TwoModes.common_majorant
#print axioms MigrationGeometry.Carrier.TwoModes.source_total
#print axioms MigrationGeometry.Carrier.TwoModes.entry_cost
#print axioms MigrationGeometry.Carrier.TwoModes.cut_entry
#print axioms MigrationGeometry.Carrier.TwoModes.error_estimate
