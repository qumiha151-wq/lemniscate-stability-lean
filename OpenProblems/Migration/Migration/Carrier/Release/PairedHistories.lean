import Migration.Carrier.Release.ExactRelease
import Migration.Carrier.Orbit.HistoryGeometry

/-! # Two families of solutions and disappearance of the release at negative slow times -/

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

variable {X₀ X U : History} {R : ℝ} {n : ℕ}

include h in
theorem Pattern.pointwise :
    ∃ C, 0 ≤ C ∧ ∀ {a b N r}, Range A B a b N δ r → ∀ t ∈ Icc a b, ∀ x,
      ‖trace (N:ℝ)⁻¹ r F t x‖ ≤ r^2*window t^2*C := by
  obtain ⟨C,k,d⟩ := h.family.bounded (block_compact isCompact_Icc δ)
  refine ⟨C,k,?_⟩
  intro a b N r u t p x
  rw [trace,norm_mul,coeffTime,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (d _ (u.member p x) _ _) (by positivity)

include d w in
theorem spatial_decay (δ : ℝ) (j : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ {a b N r}, Range A B a b N δ r → ∀ t ∈ Icc a b, ∀ x,
      ‖iteratedDeriv j (release D Y (N:ℝ)⁻¹ r t) x‖ ≤ r^2*window t^2*C := by
  have g := height_pattern D d w δ
  obtain ⟨C,k,v⟩ := (g.repeat_space j).pointwise
  refine ⟨C,k,?_⟩
  intro a b N r u t p x
  rw [release,trace_space g u p j]
  exact v u t p x

include d w in
theorem layer_decay (δ : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ {a b N r}, Range A B a b N δ r → ∀ t ∈ Icc a b,
      let H := release D Y (N:ℝ)⁻¹ r t
      (∀ x, ‖H x‖ ≤ r^2*C) ∧ (∀ x, ‖deriv H x‖ ≤ r^2*window t^2*C) := by
  obtain ⟨K,k,u⟩ := (height_pattern D d w δ).pointwise
  obtain ⟨L,l,v⟩ := spatial_decay D d w δ 1
  refine ⟨K+L,by positivity,?_⟩
  intro a b N r p t e H
  constructor
  · intro x
    refine (u p t e x).trans (mul_le_mul ?_ (le_add_of_nonneg_right l) k (sq_nonneg _))
    exact mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ (window_pos (p.time e)).le (window_le (p.time e)))
  intro x
  rw [← iteratedDeriv_one]
  exact (v p t e x).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left k) (by positivity))

theorem rate_limit : Tendsto (fun n : ℕ => TwoModes.rate n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa [TwoModes.rate,PhaseLinear.speed] using (h.pow 2).const_mul clockFactor

theorem window_limit (p : t < 0) :
    Tendsto (fun n : ℕ => window (t / TwoModes.rate n)) atTop (𝓝 0) := by
  have l : Tendsto (fun n : ℕ => TwoModes.rate n / (TwoModes.rate n - t)) atTop (𝓝 0) := by
    simpa [Pi.div_def] using rate_limit.div (rate_limit.sub_const t) (sub_ne_zero.mpr p.ne')
  apply l.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n u
  have a : 0 < TwoModes.rate n :=
    PhaseLinear.speed_pos (show (((n:ℤ):ℝ))⁻¹ ≠ 0 by positivity)
  rw [window,one_sub_div a.ne',inv_div]

end

/-! ## Simultaneous choices for every sufficiently large period count -/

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

variable {X₀ X U : History} {R : ℝ} {n : ℕ}

def train (D : Branch) (Y : ℝ → ℝ → ℂ) (r : ℝ) : History :=
  fun n => release D Y (n:ℝ)⁻¹ r

structure Paired (D : Branch) (W : Background Y A B) (r : ℝ)
    (X₀ X U : History) (R : ℝ) : Prop where
  positive : 0 < R
  runs : ∀ᶠ n : ℕ in atTop,
    let a := A / TwoModes.rate n
    let b := B / TwoModes.rate n
    Range A B a b n W.δ r ∧ Twin Y n a b (X₀ n) (X n) (train D Y r n) (U n) R

theorem paired_histories (W : Background Y A B) (p : B ≤ 0) :
    ∃ R η : ℝ, 0 < R ∧ 0 < η ∧ ∀ {r : ℝ}, r^2 ≤ η →
      ∃ X₀ X U, Paired D W r X₀ X U R := by
  classical
  obtain ⟨R,η,l,v,u⟩ := twin_solution D W 10
  refine ⟨R,η,l,v,?_⟩
  intro r h
  let good (n : ℕ) (x₀ x f : ℝ → ℝ → ℂ) :=
    let a := A / TwoModes.rate n
    let b := B / TwoModes.rate n
    Range A B a b n W.δ r ∧ Twin Y n a b x₀ x (train D Y r n) f R
  have z (n : ℕ) : ∃ x₀ x f, (∃ x₀ x f, good n x₀ x f) → good n x₀ x f := by
    by_cases k : ∃ x₀ x f, good n x₀ x f
    · obtain ⟨x₀,x,f,i⟩ := k
      exact ⟨x₀,x,f,fun _ => i⟩
    exact ⟨0,0,0,fun i => (k i).elim⟩
  choose X₀ X U e using z
  refine ⟨X₀,X,U,l,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually u] with n o
  have a := o.1
  have f := PhaseLinear.dilation W.lt.le (show (((n:ℤ):ℝ))⁻¹ ≠ 0 by positivity)
  obtain ⟨g,y₀,y,h₀,j⟩ := o.2 f (div_nonpos_of_nonpos_of_nonneg p f.pos.le) h
  refine e n ⟨y₀,y,h₀,g,?_⟩
  simpa only [train,TwoModes.rate,Int.cast_natCast] using j

variable {D : Branch} (e : Paired D W r X₀ X U R)
include e

theorem Paired.initialHistory : Histories Y A B X₀ 0 U R := by
  refine ⟨e.positive,?_⟩
  filter_upwards [e.runs] with n j
  exact ⟨by exact_mod_cast j.1.n,j.2.base,j.2.slow⟩

theorem Paired.totalHistory : Histories Y A B X (train D Y r) U R := by
  refine ⟨e.positive,?_⟩
  filter_upwards [e.runs] with n j
  exact ⟨by exact_mod_cast j.1.n,j.2.total,j.2.fast⟩

end

/-! ## Disappearance of every spatial derivative on a fixed past slice -/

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

variable {X₀ X U : History} {R : ℝ} {n : ℕ}

variable {D : Branch} (e : Paired D W r X₀ X U R) (v : t ∈ Ioo A B)

theorem clock_decay (a : t < 0) (r C : ℝ) :
    Tendsto (fun n : ℕ => r^2*window (t / TwoModes.rate n)^2*C) atTop (𝓝 0) := by
  simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul] using
    (((window_limit a).pow 2).const_mul (r^2)).mul_const C

include e v
theorem Paired.past : t < 0 := by
  obtain ⟨n,p⟩ := e.runs.exists
  have g := p.1
  have a : 0 < n := by exact_mod_cast g.n
  have l := (observation a v).1.2.trans_le g.past
  have d : 0 < TwoModes.rate n :=
    PhaseLinear.speed_pos (show (((n:ℤ):ℝ))⁻¹ ≠ 0 by positivity)
  exact (observation a v).2 ▸ mul_neg_of_pos_of_neg d l

theorem Paired.vanish (j : ℕ) {ε : ℝ} (l : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x, ‖iteratedDeriv j (atTime (train D Y r) t n) x‖ < ε := by
  obtain ⟨C,_,k⟩ := spatial_decay D W.control.base W.cycle W.δ j
  filter_upwards [e.runs,(clock_decay (e.past v) r C).eventually_lt_const l] with n i p x
  have h := observation (by exact_mod_cast i.1.n : 0 < n) v
  have b := k i.1 _ (Ioo_subset_Icc_self h.1) x
  simpa only [atTime,train,Int.cast_natCast] using b.trans_lt p

theorem Paired.small : ∃ C η, SmallAt (train D Y r) t C η := by
  obtain ⟨C,_,k⟩ := layer_decay D W.control.base W.cycle W.δ
  refine ⟨r^2*C,_,clock_decay (e.past v) r C,?_⟩
  filter_upwards [e.runs] with n i
  have h := observation (by exact_mod_cast i.1.n : 0 < n) v
  simpa only [atTime,train,Int.cast_natCast] using k i.1 _ (Ioo_subset_Icc_self h.1)

end

end Release

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Release.spatial_decay
#print axioms MigrationGeometry.Carrier.Release.layer_decay
#print axioms MigrationGeometry.Carrier.Release.window_limit
#print axioms MigrationGeometry.Carrier.Release.paired_histories
#print axioms MigrationGeometry.Carrier.Release.Paired.totalHistory
#print axioms MigrationGeometry.Carrier.Release.Paired.vanish
#print axioms MigrationGeometry.Carrier.Release.Paired.small
