import Migration.Carrier.Junction.TracedComparisons

/-! # Selecting and rescaling regular continuations with the same physical clock -/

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

/-- The microscopic duration is fixed before choosing the period.
The initial trace of the macroscopic piece is the actual rescaled endpoint. -/
theorem continue_regular (v : Linked D W r 9 X₀ P U F G)
    (w : Forward Z) (p : Z 0 = D.trajectory r 0) (q : Relaxation (Y 0) Z)
    (s : 0 ≤ S) (b : Benchmark S X) (e : X 0 = Y 0) (h : 0 < ε) :
    ∃ t η, 0 < t ∧ 0 < η ∧ ∀ᶠ N : ℤ in atTop, ∀ κ : ℝ, |κ| ≤ η →
      ∃ H V, Continuation (Y 0) Z X H V P N t S κ ε ∧
        RegularPiece 0 t 5 H ∧ RegularPiece 0 S 5 V := by
  obtain ⟨A₀,δ,a,d,o⟩ := choose_last s b h
  have m := terminal_phase W
  have u := drift_pos
  have f : 0 < A₀/3 := by positivity
  obtain ⟨t,l,y⟩ := q (A₀/3/(2*drift⁻¹)) (by positivity)
  have z := v.remaining w p
  have g := (v.inputs w p (by decide : 1 ≤ 6) t).2.2
  obtain ⟨C,H,ρ,c,h₀,i,k⟩ := choose_first m w g.1
    (z.mono fun _ j => shifted_trace m w j) l.le
  obtain ⟨K,k₀,j⟩ := placement_bound m w l.le y (add_nonneg v.positive.le v.nonneg) v.nonneg c
  obtain ⟨μ,j₀,j₁⟩ := small_target (C:=drift⁻¹*H) f (by positivity)
  refine ⟨t,min δ (min ρ μ),l,lt_min d (lt_min i j₀),?_⟩
  filter_upwards [z,k,small_inverse_period k₀ f,zoom_large,eventually_gt_atTop (0:ℤ)]
    with N r₀ v₀ x₀ y₀ n κ x
  have j₂ : |κ / (zoom N)^2| ≤ min ρ μ := by
    rw [abs_div,abs_of_nonneg (sq_nonneg (zoom N))]
    exact (div_le_self (abs_nonneg κ) (one_le_pow₀ y₀)).trans (x.trans (min_le_right _ _))
  obtain ⟨R,r₁,r₂⟩ := v₀ _ (j₂.trans (min_le_left _ _))
  have b₀ : Macroscopic.Trace (reduce N (R t) - X 0) A₀ := by
    rw [e]
    apply (j n r₀ r₂).enlarge
    rw [mul_div_cancel₀ _ (by positivity : 2*drift⁻¹ ≠ 0)]
    linarith [j₁ _ (j₂.trans (min_le_right _ _))]
  obtain ⟨V,i₀,i₁,i₂⟩ := o _ b₀ κ (x.trans (min_le_left _ _))
  exact ⟨R,V,⟨r₂.initial.trans (g.2 N),⟨_,r₂⟩,i₀,i₂⟩,r₁,i₁⟩

end

/-! ## Transport of joint spatial derivatives and one-sided velocities to a common clock -/

section
open Wiener Evolution Frequency LongPeriod CellFourier Reconstruction Damped Terminal
open Modulation Release Orbit Macroscopic
variable {a b A B S C E F G J K L M r t x κ : ℝ} {N : ℤ} {j i : ℕ}
  {X Y Z H : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {f g : Wiener.Field a b}

variable {k : ℝ} {φ : ℝ → ℂ}

theorem resize_jet (k r : ℝ) (φ : ℝ → ℂ) (i : ℕ) :
    iteratedDeriv i (resize k r φ) =
      fun x => (k:ℂ)⁻¹ * (r:ℂ)^i * iteratedDeriv i φ (r*x) := by
  induction i with
  | zero => simp; rfl
  | succ i ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    funext x
    rw [deriv_const_mul_field,deriv_comp_mul_left,Complex.real_smul,pow_succ]
    ring

theorem RegularPiece.lower (d : RegularPiece a b j X) (w : i ≤ j) :
    RegularPiece a b i X := ⟨d.spatial.lower w,d.velocity⟩

theorem RegularPiece.restrict (d : RegularPiece a b j X) (u : a ≤ A) (v : B ≤ b) :
    RegularPiece A B j X := by
  let ι (t : Icc A B) : Icc a b := ⟨_, Icc_subset_Icc u v t.property⟩
  have c : Continuous (fun p : Cylinder A B => (ι p.1,p.2)) :=
    ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd
  refine ⟨⟨fun t => d.spatial.space (ι t),fun i h => (d.spatial.joint i h).comp c⟩,?_⟩
  obtain ⟨g,m,y⟩ := d.velocity
  exact ⟨_,m.comp c,fun t h => y (ι t) (Ioo_subset_Ioo u v h)⟩

theorem RegularPiece.scale (d : RegularPiece a b j X)
    (p : ∀ t ∈ Icc A B, k^4*t ∈ Icc a b)
    (q : ∀ t ∈ Ioo A B, k^4*t ∈ Ioo a b) (r : ℝ) :
    RegularPiece A B j (replay k r X) := by
  let ι (t : Icc A B) : Icc a b := ⟨_, p _ t.property⟩
  let m (x : Cylinder A B) := (ι x.1,r*x.2)
  have c : Continuous m :=
    ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
      (continuous_const.mul continuous_snd)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro τ
    exact contDiff_const.mul ((d.spatial.space (ι τ)).comp (contDiff_const.mul contDiff_id))
  · intro i h
    have e : Damped.jet i (Release.read (a:=A) (b:=B) (replay k r X)) =
        fun y => (k:ℂ)⁻¹ * (r:ℂ)^i * Damped.jet i (Release.read X) (m y) :=
      funext fun y => congrFun (resize_jet k r (X (ι y.1)) i) _
    rw [e]
    exact continuous_const.mul ((d.spatial.joint i h).comp c)
  obtain ⟨g,v,w⟩ := d.velocity
  refine ⟨fun y => (k:ℂ)⁻¹ * ((k^4*1:ℝ) • g (m y)),
    continuous_const.mul ((v.comp c).const_smul (k^4*1:ℝ)),?_⟩
  intro t h x
  exact ((w (ι t) (q t h) (r*x)).scomp (t:ℝ) ((hasDerivAt_id' (t:ℝ)).const_mul (k^4))).const_mul _

theorem RegularPiece.actual (d : RegularPiece a b j X) (p : 0 < N) :
    RegularPiece (realTime N a) (realTime N b) j (Macroscopic.actual N X) := by
  have l := pow_pos (zoom_pos p) 4
  exact d.scale (fun _ y => ⟨(div_le_iff₀' l).mp y.1,(le_div_iff₀' l).mp y.2⟩)
    (fun _ y => ⟨(div_lt_iff₀' l).mp y.1,(lt_div_iff₀' l).mp y.2⟩) _

end

end Junction

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Junction.continue_regular
#print axioms MigrationGeometry.Carrier.Junction.resize_jet
#print axioms MigrationGeometry.Carrier.Junction.RegularPiece.actual
