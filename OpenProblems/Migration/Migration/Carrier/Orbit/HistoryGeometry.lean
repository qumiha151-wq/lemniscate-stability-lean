import Migration.Carrier.Orbit.EmbeddedPhase

/-! # Position, initial simplicity, length and gap margins at fixed slow times -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Orbit

section

open Modulation Reconstruction
variable {Y X U V : ℝ → ℝ → ℂ} {A B a b t C F δ ε m : ℝ} {N : ℤ}
  (D : Background Y A B)

abbrev History := ℕ → ℝ → ℝ → ℂ

def atTime (X : History) (t : ℝ) (n : ℕ) := X n (t / TwoModes.rate n)

def reduced (X : History) (t : ℝ) (n : ℕ) := Repeat.normalize n (atTime X t n)

structure Histories (Y : ℝ → ℝ → ℂ) (A B : ℝ) (X V U : History) (F : ℝ) : Prop where
  positive : 0 < F
  tracks : ∀ᶠ n : ℕ in atTop, 0 < n ∧
    let a := A / TwoModes.rate n
    let b := B / TwoModes.rate n
    OrbitLaw n a b (X n) ∧ Tracking Y n a b (X n) (V n) (U n) F

include D in
theorem exact_history : ∃ F W H, Histories Y A B W 0 H F := by
  classical
  obtain ⟨F,p,q⟩ := quantitative_background D 0
  let good (n : ℕ) (X U : ℝ → ℝ → ℂ) :=
    let a := A / TwoModes.rate n
    let b := B / TwoModes.rate n
    OrbitLaw n a b X ∧ Tracking Y n a b X 0 U F
  have k (n : ℕ) : ∃ X U, (∃ X U, good n X U) → good n X U := by
    by_cases m : ∃ X U, good n X U
    · obtain ⟨X,U,h⟩ := m
      exact ⟨X,U,fun _ => h⟩
    exact ⟨0,0,fun y => (m y).elim⟩
  choose W H s using k
  refine ⟨F,W,H,p,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually q] with n d
  have v := d.1
  exact ⟨by exact_mod_cast v,s n (d.2 (PhaseLinear.dilation D.lt.le
    (show (((n:ℤ):ℝ))⁻¹ ≠ 0 by positivity)))⟩

theorem observation {n : ℕ} (p : 0 < n) (w : t ∈ Ioo A B) :
    t / TwoModes.rate n ∈ Ioo (A / TwoModes.rate n) (B / TwoModes.rate n) ∧
    TwoModes.rate n * (t / TwoModes.rate n) = t := by
  have v : 0 < TwoModes.rate n :=
    PhaseLinear.speed_pos (show (((n:ℤ):ℝ))⁻¹ ≠ 0 by positivity)
  exact ⟨⟨div_lt_div_of_pos_right w.1 v,div_lt_div_of_pos_right w.2 v⟩,mul_div_cancel₀ _ v.ne'⟩

end

/-! ## A single embedded slice suffices for the initial geometry and length limit -/

section

open Modulation Reconstruction
variable {Y X U V : ℝ → ℝ → ℂ} {A B a b t C F δ ε m : ℝ} {N : ℤ}
  (D : Background Y A B)

variable {W L H : History} {η : ℕ → ℝ}
  (h : Histories Y A B W L H F) (w : t ∈ Ioo A B)

def SmallAt (L : History) (t C : ℝ) (η : ℕ → ℝ) : Prop :=
  Tendsto η atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop,
    (∀ x, ‖atTime L t n x‖ ≤ C) ∧ (∀ x, ‖deriv (atTime L t n) x‖ ≤ η n)

theorem empty_at (t : ℝ) : SmallAt 0 t 0 0 :=
  ⟨tendsto_const_nhds,Eventually.of_forall fun _ => by simp [atTime]⟩

include h w

theorem Histories.fit (s : SmallAt L t C η) :
    ∀ᶠ n : ℕ in atTop, ContDiff ℝ 1 (atTime W t n) ∧
      Chord.Fit (Y t) (deriv (Y t)) (atTime W t n) n (F+C) (F*(n:ℝ)⁻¹+η n) := by
  filter_upwards [h.tracks,s.2] with n v l
  obtain ⟨e,p,q⟩ := v
  obtain ⟨u,y⟩ := observation e w
  have a := Tracking.with_layer (by exact_mod_cast e : 0 < (n:ℤ)) p q u l.1 l.2
  rw [y,Int.cast_natCast] at a
  exact ⟨(p.space _ u).of_le (by decide),a⟩

theorem Histories.start (s : SmallAt L t C η) (d : Gap.Embedded (Y t)) :
    Gap.Start (Y t) (atTime W t) (F+C) (fun n => F*(n:ℝ)⁻¹+η n) := by
  have f := Histories.fit h w s
  have e : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  exact ⟨d,by simpa only [mul_zero,add_zero] using (e.const_mul F).add s.1,
    f.mono (fun _ k => k.1),f.mono (fun _ k => k.2)⟩

include D in
theorem Histories.initial (s : SmallAt L t C η) (d : InjOn (Y t) (Ico 0 (2*π))) :
    (∀ᶠ n : ℕ in atTop, Gap.Embedded (reduced W t n)) ∧
    Tendsto (fun n => Repeat.length (reduced W t n)) atTop
      (𝓝 (Repeat.length (Y t)/drift)) ∧
    ∀ r > 0, ∀ᶠ n : ℕ in atTop, Gap.Near (reduced W t n) (Y t) r := by
  have j := phase_embedded D.control.base D.cycle (Ioo_subset_Icc_self w) d
  have f := Histories.start h w s j
  exact ⟨f.embedded,f.length,fun _ v => f.near v⟩

end

/-! ## Uniform positional convergence at a later observation does not require small terminal slopes -/

section

open Modulation Reconstruction
variable {Y X U V : ℝ → ℝ → ℂ} {A B a b t C F δ ε m : ℝ} {N : ℤ}
  (D : Background Y A B)

variable {W L H : History} {η : ℕ → ℝ}
  (h : Histories Y A B W L H F) (w : t ∈ Ioo A B)

def BoundedAt (L : History) (t C : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ x, ‖atTime L t n x‖ ≤ C

theorem SmallAt.bounded (s : SmallAt L t C η) : BoundedAt L t C :=
  s.2.mono fun _ q => q.1

include h w

theorem Histories.correct (s : BoundedAt L t C) :
    ∀ᶠ n : ℕ in atTop, ContDiff ℝ 1 (reduced W t n) ∧
      Function.Periodic (reduced W t n) (2*π) ∧
      ∀ x, ‖reduced W t n x - Y t x‖ ≤ (F+C)/((n:ℝ)*drift) := by
  filter_upwards [h.tracks,s] with n u l
  obtain ⟨p,r,z⟩ := u
  obtain ⟨q,d⟩ := observation p w
  have pos : 0 < (n:ℝ) := by positivity
  have j := mul_pos pos drift_pos
  refine ⟨Gap.normalize_smooth n ((r.space _ q).of_le (by decide)),?_,?_⟩
  · intro x
    have per : Function.Periodic (atTime W t n) ((n:ℝ)*(2*π)) := by
      simpa only [atTime,Int.cast_natCast] using r.closed _ q
    rw [reduced,Gap.normalize_eq,Gap.normalize_eq,mul_add,per ((n:ℝ)*x)]
  intro x
  have b := z.near _ (Ioo_subset_Icc_self q) ((n:ℝ)*x)
  rw [center,d,Int.cast_natCast,mul_div_cancel_left₀ _ pos.ne'] at b
  have k : ‖atTime W t n (n*x) - (((n:ℝ)*drift:ℝ):ℂ)*Y t x‖ ≤ F+C := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add b ?_)
    rw [add_sub_cancel_left]
    exact l _
  rw [reduced,Gap.normalize_eq,
    show ((((n:ℝ)*drift)⁻¹ : ℝ):ℂ) * atTime W t n (n*x) - Y t x =
      ((((n:ℝ)*drift)⁻¹ : ℝ):ℂ) * (atTime W t n (n*x) - (((n:ℝ)*drift : ℝ):ℂ) * Y t x) by
        rw [mul_sub,← mul_assoc,← Complex.ofReal_mul,inv_mul_cancel₀ j.ne',
          Complex.ofReal_one,one_mul],
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr j),div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left k (inv_pos.mpr j).le

theorem Histories.approach (s : BoundedAt L t C) {r : ℝ} (p : 0 < r) :
    ∀ᶠ n : ℕ in atTop, Gap.Near (reduced W t n) (Y t) r := by
  have a : Tendsto (fun n : ℕ => (F+C)/((n:ℝ)*drift)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const drift_pos)
  filter_upwards [Histories.correct h w s,a.eventually_lt_const p] with n g d
  exact Gap.Near.of_same fun x _ => by rw [dist_eq_norm]; exact (g.2.2 x).trans d.le

end

/-! ## One solved sequence with all regular observations and length measured on the original traversal -/

section

open Modulation Reconstruction
variable {Y X U V : ℝ → ℝ → ℂ} {A B a b t C F δ ε m : ℝ} {N : ℤ}
  (D : Background Y A B)

variable {W L H : History} {η : ℕ → ℝ}
  (h : Histories Y A B W L H F) (w : t ∈ Ioo A B)

include D h w in
theorem Histories.length (s : SmallAt L t C η) :
    Tendsto (fun n => Repeat.length (reduced W t n)) atTop (𝓝 (Repeat.length (Y t)/drift)) := by
  have k := Histories.fit h w s
  have z := smooth_slice (D.control.base.smooth _ (Ioo_subset_Icc_self w))
  have e : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have u : Tendsto (fun n : ℕ => F*(n:ℝ)⁻¹+η n) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (e.const_mul F).add s.1
  apply Repeat.length_first (z.continuous_deriv (by decide)) (k.mono fun _ g => g.1) u
  filter_upwards [k] with n r x _
  simpa only [mul_div_cancel_left₀ _ r.2.pos.ne'] using r.2.slope (n*x)

theorem Histories.separation (h : Histories Y A B W L H F) (w : t ∈ Ioo A B)
    (s : SmallAt L t C η) (d : Gap.Embedded (Y t)) {v : ℂ}
    {Z : ℝ → ℂ} {R : ℝ} (e : ‖v‖ = 1) (u : Continuous Z)
    (g : R*(Repeat.length (Y t)/drift) < Gap.gap v (Y t) Z) :
    ∃ r δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ X, Continuous X → Gap.Near X Z δ →
      Gap.Window v r R δ (reduced W t n) X ∧
      R < Gap.gap v (reduced W t n) X / Repeat.length (reduced W t n) := by
  obtain ⟨r,δ,p,a⟩ := (Histories.start h w s d).margin e u g
  refine ⟨r,δ,p,?_⟩
  filter_upwards [a] with n z
  exact fun X m k => ⟨z X m k,(z X m k).ratio p.le⟩

theorem simple_observations {ε : ℝ} (e : 0 < ε) (l : A < B)
    (h : RegularOn Y (Icc (A-ε) (B+ε))) (p : Modulation.Cyclic Y) (f : Follows Y (Icc A B)) :
    ∃ F W H, Histories Y A B W 0 H F ∧ ∀ t ∈ Ioo A B,
      (∀ᶠ n : ℕ in atTop, ∀ x, ‖reduced W t n x - Y t x‖ ≤ F/((n:ℝ)*drift)) ∧
      Tendsto (fun n => Repeat.length (reduced W t n)) atTop (𝓝 (Repeat.length (Y t)/drift)) ∧
      (InjOn (Y t) (Ico 0 (2*π)) → ∀ᶠ n : ℕ in atTop, Gap.Embedded (reduced W t n)) := by
  obtain ⟨D⟩ := prepare e l h p f
  obtain ⟨F,W,H,z⟩ := exact_history D
  refine ⟨F,W,H,z,fun t w => ⟨?_,Histories.length D z w (empty_at t),fun d => ?_⟩⟩
  · filter_upwards [Histories.correct z w (empty_at t).bounded] with n r
    simpa only [add_zero] using r.2.2
  have y := Histories.initial D z w (empty_at t) d
  exact y.1

end

end Orbit

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Orbit.exact_history
#print axioms MigrationGeometry.Carrier.Orbit.observation
#print axioms MigrationGeometry.Carrier.Orbit.Histories.fit
#print axioms MigrationGeometry.Carrier.Orbit.Histories.start
#print axioms MigrationGeometry.Carrier.Orbit.Histories.initial
#print axioms MigrationGeometry.Carrier.Orbit.Histories.correct
#print axioms MigrationGeometry.Carrier.Orbit.Histories.approach
#print axioms MigrationGeometry.Carrier.Orbit.Histories.length
#print axioms MigrationGeometry.Carrier.Orbit.Histories.separation
#print axioms MigrationGeometry.Carrier.Orbit.simple_observations
