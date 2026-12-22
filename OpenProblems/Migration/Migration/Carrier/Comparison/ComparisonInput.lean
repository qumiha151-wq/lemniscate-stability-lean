import Migration.Carrier.Comparison.ShiftedReference

/-! # All comparison data at the exact joining time of the embedded-start histories -/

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
  {z a b c ζ : ℂ} {p : Fields}

variable (h : Phase γ) (w : Forward Z) {y : ℝ} {q : Site}

open Evolution Wiener
variable {S t₀ t₁ K M δ : ℝ} {N : ℤ} {j : ℕ}

open Terminal
variable {F G : ℝ} {u : ℝ → ℂ} {V : Offsets} {i : ℕ}


variable (v : ∀ᶠ N : ℤ in atTop, Admissible N (j+3) (V N) F G) (l : 0 ≤ G)

def mixedSpeed (γ : ℝ → ℂ) (Z : ℝ → ℝ → ℂ) : Sequence :=
  along (diff ds (localSlope γ Z)) +
    ((fun N _ _ => (((N:ℝ)⁻¹:ℝ):ℂ)) : Sequence) * along (diff ds (diff dy (ripple γ Z)))

theorem small_factor : Uniform (fun N _ _ => (((N:ℝ)⁻¹:ℝ):ℂ)) := by
  intro S j
  refine ⟨1,zero_le_one,?_⟩
  intro a b _ N n
  have m := Wiener.Bound.cap_const (a:=a) (b:=b) N j (((N:ℝ)⁻¹:ℝ):ℂ)
  rw [Complex.norm_of_nonneg (by positivity)] at m
  exact m.enlarge (Orbit.unit_e n)

include h w
theorem mixed_uniform : Uniform (mixedSpeed γ Z) :=
  ((slope_smooth h w).diff ds).along.add
    (small_factor.mul (((ripple_smooth h w).diff dy).diff ds).along)

theorem shifted_time (l : 0 ≤ t) (N : ℤ) (x : ℝ) :
    HasDerivAt (fun s => shifted γ Z V N s x) (dt (shifted γ Z V N) t x) t :=
  ((reference_time h w N l x).add_const (V N x)).differentiableAt.hasDerivAt

theorem mixed_derivative (n : 0 < N) (d : Differentiable ℝ (V N)) (p : 0 ≤ t) (x : ℝ) :
    HasDerivWithinAt (fun s => deriv (shifted γ Z V N s) x)
      (mixedSpeed γ Z N t x) (Ici 0) t := by
  let e := (N:ℝ)⁻¹
  let A (s : ℝ) := localSlope γ Z (s,e*x,x) +
    (e:ℂ)*diff dy (ripple γ Z) (s,e*x,x) + deriv (V N) x
  have k (s : ℝ) (b : 0 ≤ s) : deriv (shifted γ Z V N s) x = A s :=
    ((reference_speed h w n b x).add (d x).hasDerivAt).deriv
  have c : HasDerivAt A (mixedSpeed γ Z N t x) t :=
    (((slope_smooth h w).in_t p (e*x) x).add
      ((((ripple_smooth h w).diff dy).in_t p (e*x) x).const_mul (e:ℂ))).add_const (deriv (V N) x)
  exact c.hasDerivWithinAt.congr k (k t p)

end

/-! ## Reference bounds, uniform in the growing period -/

section
open Modulation Release Reconstruction
variable {X Z Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {t x s e g : ℝ}
  {z a b c ζ : ℂ} {p : Fields}

variable (h : Phase γ) (w : Forward Z) {y : ℝ} {q : Site}

open Evolution Wiener
variable {S t₀ t₁ K M δ : ℝ} {N : ℤ} {j : ℕ}

open Terminal
variable {F G : ℝ} {u : ℝ → ℂ} {V : Offsets} {i : ℕ}


variable (v : ∀ᶠ N : ℤ in atTop, Admissible N (j+3) (V N) F G) (l : 0 ≤ G)

theorem Tracks.spatial_bound {A B : Sequence} (u : Tracks S j A B) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ N : ℤ in atTop, ∀ t ∈ Icc 0 S, Spatial j (A N t) K := by
  obtain ⟨C,l,h⟩ := u
  refine ⟨C,l,?_⟩
  filter_upwards [h] with N c t b
  exact cap_spatial (c Subset.rfl).1 ⟨t,b⟩

theorem Small.lower {A : Sequence} (u : Small S j A) (d : i ≤ j) : Small S i A := by
  obtain ⟨C,l,h⟩ := u
  refine ⟨C,l,?_⟩
  filter_upwards [h] with N c a b k
  exact lower_cap (c k) d

structure RegularSlab (S : ℝ) (j : ℕ) (A : Sequence) (z : Sequence) (N : ℤ)
    (m C : ℝ) : Prop where
  closed : ∀ t ∈ Icc 0 S, Function.Periodic (A N t) ((N:ℝ)*(2*π))
  space : ∀ t ∈ Icc 0 S, ContDiff ℝ (↑(j+3:ℕ)+1) (A N t)
  speed : ∀ t ∈ Icc 0 S, ∀ x, m ≤ ‖deriv (A N t) x‖
  slope : ∀ t ∈ Icc 0 S, Spatial j (deriv (A N t)) C
  time : ∀ t ∈ Icc 0 S, ∀ x, HasDerivAt (fun s => A N s x) (dt (A N) t x) t
  velocity : ∀ t ∈ Icc 0 S, Spatial j (dt (A N) t) C
  mixed : ∀ t ∈ Icc 0 S, ∀ x, HasDerivWithinAt (fun s => deriv (A N s) x)
    (z N t x) (Ici 0) t
  mixedSize : ∀ t ∈ Icc 0 S, Spatial j (z N t) C

include h w v l
theorem shifted_slab (S : ℝ) :
    ∃ m C, 0 < m ∧ 0 ≤ C ∧ ∀ᶠ N : ℤ in atTop,
      RegularSlab S j (shifted γ Z V) (mixedSpeed γ Z) N m C := by
  have b := shifted_prepared h w v l S
  obtain ⟨m,p,d⟩ := b.immersed h w
  obtain ⟨c₁,p₁,u₁⟩ := (b 0).spatial_bound
  obtain ⟨c₂,p₂,u₂⟩ := (b 4).spatial_bound
  obtain ⟨c₃,p₃,u₃⟩ := ((mixed_uniform h w).tracks S j).spatial_bound
  refine ⟨m,c₁+c₂+c₃,p,by positivity,?_⟩
  filter_upwards [v,d,u₁,u₂,u₃,shifted_regular h w v S,eventually_gt_atTop (0:ℤ)]
    with N a r f g k u n
  exact ⟨fun t q => (u t q).1,fun t q => (u t q).2,r,
    fun t q => (f t q).enlarge (by linarith),fun t q x => shifted_time h w q.1 N x,
    fun t q => (g t q).enlarge (by linarith),
    fun t q => mixed_derivative h w n a.differentiable q.1,
    fun t q => (k t q).enlarge (by linarith)⟩

end

/-! ## Both microscopic reference motions and the exact joining identity -/

section
open Modulation Release Reconstruction
variable {X Z Y : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {t x s e g : ℝ}
  {z a b c ζ : ℂ} {p : Fields}

variable (h : Phase γ) (w : Forward Z) {y : ℝ} {q : Site}

open Evolution Wiener
variable {S t₀ t₁ K M δ : ℝ} {N : ℤ} {j : ℕ}

open Terminal
variable {F G : ℝ} {u : ℝ → ℂ} {V : Offsets} {i : ℕ}


variable (v : ∀ᶠ N : ℤ in atTop, Admissible N (j+3) (V N) F G) (l : 0 ≤ G)

structure Input (γ : ℝ → ℂ) (Z : ℝ → ℝ → ℂ) (S : ℝ) (j : ℕ)
    (A : Sequence) : Prop where
  regular : ∃ m C, 0 < m ∧ 0 ≤ C ∧ ∀ᶠ N : ℤ in atTop,
      RegularSlab S j A (mixedSpeed γ Z) N m C
  data : Prepared γ Z S j (measure A)
  leading : Small S j (fun N t x => (speedScale (deriv (A N t) x):ℂ) -
    (speedScale (localSlope γ Z (observe N t x)):ℂ))
  vector : Small S j (vectorError γ Z (measure A))
  normal : Small S j (physicalError A)
  holder : HolderError S A

include h w v l
theorem shifted_input (p : 1 ≤ j) (S : ℝ) : Input γ Z S j (shifted γ Z V) := by
  have u := shifted_prepared h w v l S
  have d := shifted_normal h w v l S
  exact ⟨shifted_slab h w v l S,u,u.leading h w,u.vector h w,d,normal_holder (d.lower p)⟩

end

/-! ## A comparison input for the actual embedded-start history, conditional on the forward cell -/

section
open Terminal Modulation Orbit Release Departure Reconstruction
variable {Y : ℝ → ℝ → ℂ} {A B a b F G η r t d : ℝ} {N : ℤ} {j : ℕ}
  {W : Background Y A 0} {D : Branch}
variable {X₀ X U : Sequence}

variable {Z : ℝ → ℝ → ℂ}


variable (v : Linked D W r (j+3) X₀ X U F G) (w : Forward Z) (l : Z 0 = D.trajectory r 0)

include v w l
theorem Linked.inputs (p : 1 ≤ j) (S : ℝ) :
    Input (Y 0) Z S j (shifted (Y 0) Z (fun N => U N 0)) ∧
    (∀ᶠ N : ℤ in atTop, Spatial (j+4)
      (X N 0 - shifted (Y 0) Z (fun N => U N 0) N 0) (G*(N:ℝ)⁻¹)) ∧
    Input (Y 0) Z S j (shifted (Y 0) Z (remainder (Y 0) Z X)) ∧
    (∀ N, shifted (Y 0) Z (remainder (Y 0) Z X) N 0 = X N 0) :=
  ⟨shifted_input (terminal_phase W) w v.translation v.nonneg p S,v.placed l,
    shifted_input (terminal_phase W) w (v.remaining w l) v.nonneg p S,
    shifted_start _ _ _⟩

omit v w l
theorem realized_input {ε : ℝ} (s : 0 < ε) (c : A < 0)
    (h : RegularOn Y (Icc (A-ε) (0+ε))) (b : Modulation.Cyclic Y)
    (m : Follows Y (Icc A 0)) (a : PhaseSimple Y A 0) :
    ∃ (W : Background Y A 0) (D : Branch) (F G κ : ℝ),
      0 < F ∧ 0 ≤ G ∧ 0 < κ ∧ ∀ᶠ d in 𝓝[>] (0:ℝ),
      D.Matches d ∧ ∃ X₀ X U, Linked D W (D.cut d) 9 X₀ X U F G ∧
        SimplePhase (positivePart X) A 0 κ ∧
        (∀ t ∈ Ioo A 0,
          (∀ᶠ n : ℕ in atTop, Gap.Embedded (Orbit.reduced (positivePart X) t n)) ∧
          Tendsto (fun n => Repeat.length (Orbit.reduced (positivePart X) t n)) atTop
            (𝓝 (Repeat.length (Y t)/drift))) ∧
        ∀ Z, Forward Z → Z 0 = D.trajectory (D.cut d) 0 →
          ∃ V : Offsets, (∀ᶠ N : ℤ in atTop, Admissible N 9 (V N) (F+G) G) ∧
            (∀ N, shifted (Y 0) Z V N 0 = X N 0) ∧
              ∀ S, Input (Y 0) Z S 6 (shifted (Y 0) Z V) := by
  obtain ⟨W⟩ := prepare s c h b m
  obtain ⟨D,_⟩ := Branch.exists_branch 10
  obtain ⟨F,G,κ,k,g,p,u⟩ := linked_projection D W 9 a
  refine ⟨W,D,F,G,κ,k,g,p,?_⟩
  filter_upwards [u] with d q
  obtain ⟨z,X₀,X,U,e,t⟩ := q
  refine ⟨z,X₀,X,U,e,t,?_,?_⟩
  · intro y r
    have l := e.original.paired.start_slice r (a _ (Ioo_subset_Icc_self r))
    exact ⟨l.1,l.2.1⟩
  intro Z w l
  exact ⟨_,e.remaining w l,shifted_start _ _ _,fun S =>
    (e.inputs (j:=6) w l (by decide) S).2.2.1⟩

end

end Comparison

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Comparison.mixed_uniform
#print axioms MigrationGeometry.Carrier.Comparison.shifted_time
#print axioms MigrationGeometry.Carrier.Comparison.mixed_derivative
#print axioms MigrationGeometry.Carrier.Comparison.shifted_slab
#print axioms MigrationGeometry.Carrier.Comparison.shifted_input
#print axioms MigrationGeometry.Carrier.Comparison.Linked.inputs
#print axioms MigrationGeometry.Carrier.Comparison.realized_input
