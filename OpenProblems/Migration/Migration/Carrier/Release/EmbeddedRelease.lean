import Migration.Carrier.Release.PairedHistories

/-! # Uniform simplicity and length and gap estimates for the actual release -/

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

variable {D : Branch} (e : Paired D W r X₀ X U R) (v : t ∈ Ioo A B)

include e v

theorem Paired.approximation :
    ∃ K, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ x,
      ‖Orbit.reduced X t n x - Y t x‖ ≤ K/((n:ℝ)*drift) := by
  obtain ⟨C,k,z⟩ := layer_decay D W.control.base W.cycle W.δ
  have a : BoundedAt (train D Y r) t (r^2*C) := by
    filter_upwards [e.runs] with n i
    have b := observation (by exact_mod_cast i.1.n : 0 < n) v
    simpa only [atTime,train,Int.cast_natCast] using
      (z i.1 _ (Ioo_subset_Icc_self b.1)).1
  exact ⟨R+r^2*C,add_pos_of_pos_of_nonneg e.positive (by positivity),
    (e.totalHistory.correct v a).mono fun _ h => h.2.2⟩

theorem Paired.length_limit :
    Tendsto (fun n => Repeat.length (Orbit.reduced X t n)) atTop
      (𝓝 (Repeat.length (Y t)/drift)) := by
  obtain ⟨_,_,l⟩ := e.small v
  exact Histories.length W e.totalHistory v l

theorem Paired.start_slice (h : InjOn (Y t) (Ico 0 (2*π))) :
    (∀ᶠ n : ℕ in atTop, Gap.Embedded (Orbit.reduced X t n)) ∧
    Tendsto (fun n => Repeat.length (Orbit.reduced X t n)) atTop
      (𝓝 (Repeat.length (Y t)/drift)) ∧
    ∀ c > 0, ∀ᶠ n : ℕ in atTop, Gap.Near (Orbit.reduced X t n) (Y t) c := by
  obtain ⟨_,_,l⟩ := e.small v
  exact Histories.initial W e.totalHistory v l h

theorem Paired.strict_margin (h : InjOn (Y t) (Ico 0 (2*π))) {ν : ℂ}
    {Z : ℝ → ℂ} {b₀ : ℝ} (p : ‖ν‖ = 1) (u : Continuous Z)
    (g : b₀*(Repeat.length (Y t)/drift) < Gap.gap ν (Y t) Z) :
    ∃ s δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ V, Continuous V → Gap.Near V Z δ →
      Gap.Window ν s b₀ δ (Orbit.reduced X t n) V ∧
      b₀ < Gap.gap ν (Orbit.reduced X t n) V / Repeat.length (Orbit.reduced X t n) := by
  obtain ⟨_,_,l⟩ := e.small v
  have d := phase_embedded W.control.base W.cycle (Ioo_subset_Icc_self v) h
  exact e.totalHistory.separation v l d p u g

end

/-! ## One chord scale for every observation and all small fixed amplitudes -/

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

def SimplePhase (X : History) (A B m : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ t ∈ Ioo (A / TwoModes.rate n) (B / TwoModes.rate n),
    SimpleAt (X n t) n m

theorem uniform_chords (W : Background Y A B) (s : PhaseSimple Y A B)
    {R : ℝ} (l : 0 < R) :
    ∃ η m : ℝ, 0 < η ∧ 0 < m ∧ ∀ {r : ℝ}, r^2 ≤ η →
      ∀ {X₀ X U}, Paired D W r X₀ X U R → SimplePhase X A B m := by
  obtain ⟨C,c,v⟩ := layer_decay D W.control.base W.cycle W.δ
  obtain ⟨d,m,g,p,h⟩ := no_crossing W s (add_nonneg l.le c)
  obtain ⟨η,y,u⟩ := amplitude_radius c g
  refine ⟨η,m,y,p,?_⟩
  intro r k X₀ X U e
  obtain ⟨_,i,b⟩ := u k
  filter_upwards [e.runs,tendsto_natCast_atTop_atTop.eventually h] with n o a t z
  have j := PhaseLinear.dilation W.lt.le (show (((n:ℤ):ℝ))⁻¹ ≠ 0 by
    have p := a.1
    positivity)
  refine a.2 j o.2.total o.2.fast t z ?_ ?_
  · intro x
    have q := (v o.1 _ (Ioo_subset_Icc_self z)).1 x
    simpa only [train,Int.cast_natCast] using q.trans (mul_le_of_le_one_left c i)
  intro x
  have q := (v o.1 _ (Ioo_subset_Icc_self z)).2 x
  have f := o.1.time (Ioo_subset_Icc_self z)
  have w : r^2*window t^2*C ≤ r^2*C := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (sq_nonneg r) (pow_le_one₀ (window_pos f).le (window_le f))) c
  simpa only [train,Int.cast_natCast] using q.trans (w.trans b)

theorem embedded_release (W : Background Y A B) (p : B ≤ 0) (s : PhaseSimple Y A B) :
    ∃ R η m : ℝ, 0 < R ∧ 0 < η ∧ 0 < m ∧ ∀ {r : ℝ}, r^2 ≤ η →
      ∃ X₀ X U, Paired D W r X₀ X U R ∧ SimplePhase X A B m := by
  obtain ⟨R,δ,l,h,y⟩ := paired_histories D W p
  obtain ⟨η,m,i,u,o⟩ := uniform_chords D W s l
  refine ⟨R,min δ η,m,l,lt_min h i,u,?_⟩
  intro r k
  obtain ⟨v,w⟩ := le_min_iff.mp k
  obtain ⟨X₀,X,U,e⟩ := y v
  exact ⟨X₀,X,U,e,o w e⟩

end

end Release

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Release.Paired.start_slice
#print axioms MigrationGeometry.Carrier.Release.Paired.strict_margin
#print axioms MigrationGeometry.Carrier.Release.uniform_chords
#print axioms MigrationGeometry.Carrier.Release.embedded_release
