import Migration.Carrier.Junction.SharedClock

/-! # Three immersed time intervals with matching positions and a common strict margin -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Junction

section
open Wiener Evolution Frequency LongPeriod CellFourier Reconstruction Damped Terminal
open Modulation Release Orbit Macroscopic
variable {a b A B S C E F G J K L M r t x κ : ℝ} {N : ℤ} {j i : ℕ}
  {X Y Z H : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {f g : Wiener.Field a b}

open Comparison Corrector Departure
variable {P X₀ U : Comparison.Sequence} {ε α δ η μ : ℝ} {D : Branch}
  {W : Background Y A 0} {ν : ℂ} {n : ℕ}

/-- A closed, immersed trajectory on the whole time slab. Velocity has
one-sided limits and satisfies the normal equation in the open interval. -/
structure Segment (a b κ : ℝ) (X : ℝ → ℝ → ℂ) : Prop extends RegularPiece a b 5 X where
  closed : ∀ t ∈ Icc a b, Function.Periodic (X t) (2*π)
  speed : ∀ t ∈ Icc a b, ∀ x, deriv (X t) x ≠ 0
  law : ∀ t ∈ Ioo a b, ∀ x, normalDefect X t x = κ*Flow.curvature (X t) x

theorem resized_regular (p : 0 < N) (q : ∀ x, deriv γ x ≠ 0) :
    ∀ x, deriv (reduce N γ) x ≠ 0 := by
  have e : reduce N γ = resize (zoom N) N γ := by
    funext x
    simp only [resize,reduce,zoom,Complex.ofReal_mul,Complex.ofReal_intCast]
  intro x
  rw [e,resize_d]
  exact mul_ne_zero (mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (zoom_pos p).ne'))
    (Complex.ofReal_ne_zero.mpr (by exact_mod_cast p.ne' : (N:ℝ) ≠ 0))) (q _)

theorem segment_first (h : 0 < N) (m : RegularPiece 0 t 5 H)
    (p : Compared 0 t N 6 (κ/(zoom N)^2) X H M) :
    Segment 0 (realTime N t) κ (actual N H) := by
  have w {s} (v : s ∈ Icc 0 (realTime N t)) : (zoom N)^4*s ∈ Icc 0 t :=
    ⟨mul_nonneg (by positivity) v.1,(le_div_iff₀' (pow_pos (zoom_pos h) 4)).mp v.2⟩
  have eq (s : ℝ) : actual N H s = reduce N (H ((zoom N)^4*s)) := by
    funext x
    simp only [actual,replay,reduce,resize,zoom,Complex.ofReal_mul,Complex.ofReal_intCast]
  have u := m.actual h
  rw [show realTime N 0 = 0 from zero_div _] at u
  refine ⟨u,?_,?_,(actual_first h p).law⟩
  · intro s v
    rw [eq]
    exact reduce_period (p.closed _ (w v))
  intro s v
  rw [eq]
  exact resized_regular h (p.speed _ (w v))

theorem segment_last (m : RegularPiece 0 S 5 Z) (p : NearMotion 0 S 1 κ X Z M) :
    Segment 0 S κ Z :=
  ⟨m,fun _ e => by simpa using p.closed _ e,p.speed,p.law⟩

theorem segment_history (h : 0 < N) (m : RegularPiece a 0 5 H)
    (f : OrbitLaw N a 0 H) (i : Gap.Embedded (reduce N (H a)))
    (l : Function.Periodic (actual N H 0) (2*π)) (r : ∀ x, deriv (actual N H 0) x ≠ 0) :
    Segment (realTime N a) 0 0 (actual N H) := by
  have u := m.actual h
  rw [show realTime N 0 = 0 from zero_div _] at u
  have g := actual_free h f
  rw [← actual_eq h H a] at i
  refine ⟨u,?_,?_,g.law⟩
  · rintro t ⟨x,y⟩
    rcases x.eq_or_lt with q|q
    · exact q ▸ i.per
    rcases y.eq_or_lt with p|p
    · exact p.symm ▸ l
    simpa using g.closed t ⟨q,p⟩
  rintro t ⟨x,y⟩
  rcases x.eq_or_lt with q|q
  · exact q ▸ i.regular
  rcases y.eq_or_lt with p|p
  · exact p.symm ▸ r
  exact g.speed t ⟨q,p⟩

end

/-! ## Strict geometric windows for a family of immersed regular pieces -/

section
open Wiener Evolution Frequency LongPeriod CellFourier Reconstruction Damped Terminal
open Modulation Release Orbit Macroscopic
variable {a b A B S C E F G J K L M r t x κ : ℝ} {N : ℤ} {j i : ℕ}
  {X Y Z H : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {f g : Wiener.Field a b}

open Comparison Corrector Departure
variable {P X₀ U : Comparison.Sequence} {ε α δ η μ : ℝ} {D : Branch}
  {W : Background Y A 0} {ν : ℂ} {n : ℕ}

structure Triple (a b S κ : ℝ) (H U V : ℝ → ℝ → ℂ) : Prop where
  first : Segment a 0 0 H
  middle : Segment 0 b κ U
  last : Segment 0 S κ V
  at_zero : U 0 = H 0
  at_switch : V 0 = U b

theorem build_triple {T V : ℝ → ℝ → ℂ}
    (h : 0 < N) (s : 0 < t) (f : OrbitLaw N a 0 (P N))
    (g : RegularPiece a 0 5 (P N)) (i : Gap.Embedded (reduce N (P N a)))
    (d : Continuation γ Z X T V P N t S κ δ)
    (u : RegularPiece 0 t 5 T) (v : RegularPiece 0 S 5 V) :
    Triple (realTime N a) (realTime N t) S κ (actual N (P N)) (actual N T) V := by
  have m := d.matching h f
  obtain ⟨M,w⟩ := d.first
  have y := segment_first h u w
  have z : (0:ℝ) ∈ Icc 0 (realTime N t) :=
    left_mem_Icc.mpr (div_pos s (pow_pos (zoom_pos h) 4)).le
  refine ⟨segment_history h g f i ?_ ?_,y,segment_last v d.last,m.left,m.right⟩
  · rw [← m.left]
    exact y.closed _ z
  rw [← m.left]
  exact y.speed _ z

def Outcome (ν : ℂ) (B S l δ η : ℝ) (γ : ℝ → ℂ) :=
  ∃ a b H, a < 0 ∧ 0 < b ∧ H a = γ ∧ ∀ κ : ℝ, |κ| ≤ η →
    ∃ U V, Triple a b S κ H U V ∧ Gap.Window ν l B δ γ (V S) ∧
      B < Gap.gap ν γ (V S) / Repeat.length γ

theorem regular_outcomes (v : Linked D W r 9 X₀ P U F G) (d : Traced A 10 P)
    (w : Forward Z) (i : Z 0 = D.trajectory r 0) (m : Relaxation (Y 0) Z)
    (s : 0 < S) (b : Benchmark S X) (e : X 0 = Y 0)
    (a : α ∈ Ioo A 0) (h : InjOn (Y α) (Ico 0 (2*π)))
    (p : ‖ν‖ = 1) (g : B*(Repeat.length (Y α)/drift) < Gap.gap ν (Y α) (X S)) :
    ∃ l δ η, 0 < δ ∧ 0 < η ∧
      ∀ᶠ n : ℕ in atTop, Outcome ν B S l δ η (initialCurve P α n) := by
  have y := v.original.paired
  have j : S ∈ Icc 0 S := right_mem_Icc.mpr s.le
  obtain ⟨l,δ,c,q⟩ := y.strict_margin a h p
    (smooth_slice (b.regular.smooth S j)).continuous g
  obtain ⟨t,η,z,k,o⟩ := continue_regular v w i m s.le b e c
  refine ⟨l,δ,η,c,k,?_⟩
  filter_upwards [q,tendsto_natCast_atTop_atTop.eventually o,v.original.runs,
    (y.start_slice a h).1,tendsto_natCast_atTop_atTop.eventually d] with n q₀ o₀ r₀ h₀ d₀
  have n₀ := r₀.1.n
  have j₀ := (observation (by exact_mod_cast n₀ : 0 < n) a).1.1.le
  have u₀ := pow_pos (zoom_pos n₀) 4
  let τ := α/TwoModes.rate n
  rw [← initialCurve_eq] at h₀
  refine ⟨realTime n τ,realTime n t,actual n (P n),
    div_neg_of_neg_of_pos (div_neg_of_neg_of_pos a.2 (TwoModes.rate_pos n₀)) u₀,
    div_pos z u₀,actual_eq n₀ _ _,?_⟩
  intro κ x
  obtain ⟨T,V,i₀,m₀,b₀⟩ := o₀ κ x
  have f := restrict_orbit r₀.2.total j₀
  have t₀ := (d₀.restrict j₀ le_rfl).lower (by decide : 5 ≤ 10)
  refine ⟨_,_,build_triple n₀ z f t₀ h₀ i₀ m₀ b₀,?_⟩
  rw [initialCurve_eq]
  exact q₀ _ (i₀.last.space S j).continuous (i₀.last.near j)

end

end Junction

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Junction.segment_history
#print axioms MigrationGeometry.Carrier.Junction.segment_first
#print axioms MigrationGeometry.Carrier.Junction.segment_last
#print axioms MigrationGeometry.Carrier.Junction.regular_outcomes
