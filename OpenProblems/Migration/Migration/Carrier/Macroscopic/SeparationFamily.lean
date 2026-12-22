import Migration.Carrier.Macroscopic.SecondComparison

/-! # Exact matching, penalty conversion and a strict gap for the same initial slices -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Macroscopic

section
open Wiener Evolution Frequency LongPeriod CellFourier Reconstruction Comparison Damped Terminal
variable {a b A B K M S F G ε : ℝ} {N m : ℤ} {i j : ℕ}
  {φ ψ γ : ℝ → ℂ} {p : ℤ → Paths a b}

open Modulation Release Orbit Corrector
variable {Z X Y : ℝ → ℝ → ℂ} {V : Offsets} {H C κ t : ℝ}

variable {P : Comparison.Sequence} {U V : ℝ → ℝ → ℂ} {η : ℝ}

def zoom (N : ℤ) := (N:ℝ)*drift

theorem zoom_pos (n : 0 < N) : 0 < zoom N :=
  mul_pos (by exact_mod_cast n) drift_pos

theorem zoom_large : ∀ᶠ N : ℤ in atTop, 1 ≤ zoom N := by
  have w : Tendsto (fun N : ℤ => (N:ℝ)) atTop atTop := tendsto_intCast_atTop_atTop
  filter_upwards [w.eventually (eventually_ge_atTop (1/drift))] with N n
  exact (div_le_iff₀ drift_pos).mp n

structure Continuation (γ : ℝ → ℂ) (Z X U V : ℝ → ℝ → ℂ) (P : Comparison.Sequence)
    (N : ℤ) (t S κ ε : ℝ) : Prop where
  start : U 0 = P N 0
  first : ∃ M, Compared 0 t N 6 (κ/(zoom N)^2)
    (shifted γ Z (remainder γ Z P) N) U M
  join : V 0 = reduce N (U t)
  last : NearMotion 0 S 1 κ X V ε

theorem Handoff.propagate (h : Handoff γ Z P)
    (s : 0 ≤ S) (b : Benchmark S X) (e : X 0 = γ) (p : 0 < ε) :
    ∃ t η, 0 < t ∧ 0 < η ∧ ∀ᶠ N : ℤ in atTop, ∀ κ : ℝ, |κ| ≤ η →
      ∃ U V, Continuation γ Z X U V P N t S κ ε := by
  obtain ⟨A,δ,a,d,c⟩ := second_comparison s b p
  obtain ⟨t,ρ,q,r,g⟩ := h A a
  refine ⟨t,min ρ δ,q,lt_min r d,?_⟩
  filter_upwards [g,zoom_large] with N l n κ k
  have u : |κ/(zoom N)^2| ≤ ρ := by
    rw [abs_div,abs_of_nonneg (sq_nonneg (zoom N))]
    exact (div_le_self (abs_nonneg κ) (one_le_pow₀ n)).trans (k.trans (min_le_left _ _))
  obtain ⟨U,M,w,j,o⟩ := l _ u
  obtain ⟨V,y,v⟩ := c (reduce N (U t)) (by rw [e]; exact o) κ (k.trans (min_le_right _ _))
  exact ⟨U,V,w,⟨M,j⟩,y,v⟩

theorem NearMotion.near (m : NearMotion a b N κ X V ε) (d : t ∈ Icc a b) :
    Gap.Near (V t) (X t) ε := by
  intro x k
  refine ⟨x,k,?_⟩
  simpa [dist_eq_norm] using (m.distance t d).bound 0 (by decide) x

end

/-! ## A simultaneous strict margin measured in units of the actual initial length -/

section
open Wiener Evolution Frequency LongPeriod CellFourier Reconstruction Comparison Damped Terminal
variable {a b A B K M S F G ε : ℝ} {N m : ℤ} {i j : ℕ}
  {φ ψ γ : ℝ → ℂ} {p : ℤ → Paths a b}

open Modulation Release Orbit Corrector
variable {Z X Y : ℝ → ℝ → ℂ} {V : Offsets} {H C κ t : ℝ}

open Departure
variable {W : Background Y A 0} {D : Branch} {X₀ P U : Comparison.Sequence} {r : ℝ}

variable {ν : ℂ} {δ η α m : ℝ}

def initialCurve (P : Comparison.Sequence) (α : ℝ) (n : ℕ) :=
  reduce n (P n (α / TwoModes.rate n))

theorem initialCurve_eq (P : Comparison.Sequence) (α : ℝ) (n : ℕ) :
    initialCurve P α n = Orbit.reduced (positivePart P) α n := reduce_nat _ _

/-- The history is free. Both subsequent pieces share the same physical penalty
after unit conversion. All observations use the same times and separating line. -/
structure Separated (P : Comparison.Sequence) (γ : ℝ → ℂ) (Z X : ℝ → ℝ → ℂ)
    (ν : ℂ) (B α t S l δ η : ℝ) (n : ℕ) : Prop where
  positive : 0 < n
  free : OrbitLaw n (α / TwoModes.rate n) 0 (P n)
  simple : Gap.Embedded (initialCurve P α n)
  after : ∀ κ : ℝ, |κ| ≤ η →
    ∃ U V, Continuation γ Z X U V P n t S κ δ ∧
      Gap.Window ν l B δ (initialCurve P α n) (V S) ∧
      B < Gap.gap ν (initialCurve P α n) (V S) / Repeat.length (initialCurve P α n)

theorem restrict_orbit (p : OrbitLaw N a b X) (k : a ≤ t) :
    OrbitLaw N t b X := by
  have e : Ioo t b ⊆ Ioo a b := Ioo_subset_Ioo k le_rfl
  exact ⟨⟨fun _ w => p.closed _ (e w),fun _ w => p.space _ (e w),
    fun _ w => p.time _ (e w)⟩,fun _ w => p.regular _ (e w),fun _ w => p.free _ (e w)⟩

theorem separated (v : Linked D W r 9 X₀ P U F G)
    (u : Handoff (Y 0) Z P) (s : 0 < S) (b : Benchmark S X)
    (e : X 0 = Y 0) (a : α ∈ Ioo A 0) (i : InjOn (Y α) (Ico 0 (2*π)))
    (p : ‖ν‖ = 1) (g : B*(Repeat.length (Y α)/drift) < Gap.gap ν (Y α) (X S)) :
    ∃ t l δ η, 0 < t ∧ 0 < δ ∧ 0 < η ∧
      ∀ᶠ n : ℕ in atTop, Separated P (Y 0) Z X ν B α t S l δ η n := by
  have h := v.original.paired
  have d : S ∈ Icc 0 S := right_mem_Icc.mpr s.le
  have y := smooth_slice (b.regular.smooth S d)
  obtain ⟨l,δ,c,q⟩ := h.strict_margin a i p y.continuous g
  obtain ⟨t,η,z,k,w⟩ := u.propagate s.le b e c
  refine ⟨t,l,δ,η,z,c,k,?_⟩
  filter_upwards [q,tendsto_natCast_atTop_atTop.eventually w,v.original.runs,
    (h.start_slice a i).1] with n o j r₁ r₂
  have n₀ : 0 < n := by exact_mod_cast r₁.1.n
  refine ⟨n₀,restrict_orbit r₁.2.total (observation n₀ a).1.1.le,
    by rw [initialCurve_eq]; exact r₂,?_⟩
  intro κ m
  obtain ⟨U,V,q⟩ := j κ m
  refine ⟨U,V,q,?_⟩
  rw [initialCurve_eq]
  exact o _ (q.last.space S d).continuous (q.last.near d)

end

/-! ## Selecting a well aligned departure and keeping the full length limit -/

section
open Wiener Evolution Frequency LongPeriod CellFourier Reconstruction Comparison Damped Terminal
variable {a b A B K M S F G ε : ℝ} {N m : ℤ} {i j : ℕ}
  {φ ψ γ : ℝ → ℂ} {p : ℤ → Paths a b}

open Modulation Release Orbit Corrector
variable {Z X Y : ℝ → ℝ → ℂ} {V : Offsets} {H C κ t : ℝ}

open Departure
variable {W : Background Y A 0} {D : Branch} {X₀ P U : Comparison.Sequence} {r : ℝ}

variable {ν : ℂ} {α : ℝ}

def Releases (γ : ℝ → ℂ) (D : Branch) (d : ℝ) : Prop :=
  ∃ Z, Forward Z ∧ Z 0 = D.trajectory (D.cut d) 0 ∧ Relaxation γ Z

/-- It suffices that arbitrarily small positive departures have relaxing
cells. The time and the line are selected before the period and penalty. -/
theorem separation_family (D : Branch) (l : 0 < ε) (c : A < 0)
    (h : RegularOn Y (Icc (A-ε) (0+ε))) (y : Modulation.Cyclic Y)
    (m : Follows Y (Icc A 0)) (q : PhaseSimple Y A 0)
    (s : 0 < S) (b : Benchmark S X) (e : X 0 = Y 0)
    (a : α ∈ Ioo A 0) (p : ‖ν‖ = 1)
    (g : B*(Repeat.length (Y α)/drift) < Gap.gap ν (Y α) (X S))
    (o : ∃ᶠ d in 𝓝[>] (0:ℝ), Releases (Y 0) D d) :
    ∃ (W : Background Y A 0), ∃ d F G X₀ P U Z t l δ η μ, D.Matches d ∧
        Linked D W (D.cut d) 9 X₀ P U F G ∧ Forward Z ∧ Z 0 = D.trajectory (D.cut d) 0 ∧
        0 < t ∧ 0 < δ ∧ 0 < η ∧ 0 < μ ∧ SimplePhase (positivePart P) A 0 μ ∧
        (∀ᶠ n : ℕ in atTop, Separated P (Y 0) Z X ν B α t S l δ η n) ∧
        Tendsto (fun n => Repeat.length (initialCurve P α n)) atTop
          (𝓝 (Repeat.length (Y α)/drift)) := by
  obtain ⟨W⟩ := prepare l c h y m
  refine ⟨W,?_⟩
  obtain ⟨F,G,μ,f,_,u,v⟩ := linked_projection D W 9 q
  obtain ⟨d,k,r⟩ := (o.and_eventually v).exists
  obtain ⟨j,X₀,P,U,z,w⟩ := r
  obtain ⟨Z,b₀,b₁,b₂⟩ := k
  have i := q α (Ioo_subset_Icc_self a)
  have t₀ := linked_transfer z b₀ b₁ f.le b₂
  obtain ⟨t,l,δ,η,x,r₁,r₂,r₃⟩ := separated z t₀ s b e a i p g
  refine ⟨d,F,G,X₀,P,U,Z,t,l,δ,η,μ,j,z,b₀,b₁,x,r₁,r₂,u,w,r₃,?_⟩
  simpa only [initialCurve_eq] using (z.original.paired.start_slice a i).2.1

end

end Macroscopic

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Macroscopic.Handoff.propagate
#print axioms MigrationGeometry.Carrier.Macroscopic.NearMotion.near
#print axioms MigrationGeometry.Carrier.Macroscopic.separated
#print axioms MigrationGeometry.Carrier.Macroscopic.separation_family
