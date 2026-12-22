import Migration.Carrier.Junction.TracedHistory

/-! # Closed-interval regularity of both comparison solutions -/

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

open Comparison Corrector TraceSpace
variable {G₀ : Cylinder a b → ℝ} {u : Wiener.Field a b} {φ : ℝ → ℂ}
  {V : Offsets} {l : a ≤ b} {R : ℝ}

theorem SpatialTrace.derivatives (d : SmoothInSpace a b 5 X) :
    Continuous (Release.read (a:=a) (b:=b) (da X)) ∧
    Continuous (Release.read (a:=a) (b:=b) (da (da X))) ∧
    Continuous (Release.read (a:=a) (b:=b) (da (da (da X)))) ∧
    Continuous (Release.read (a:=a) (b:=b) (da (da (da (da X))))) := by
  have e (i) (k : i ≤ 5) := d.joint i k
  have h₁ := e 1 (by decide)
  have h₂ := e 2 (by decide)
  have h₃ := e 3 (by decide)
  have h₄ := e 4 (by decide)
  unfold Damped.jet at h₁ h₂ h₃ h₄
  simp only [iteratedDeriv_eq_iterate,Function.iterate_succ_apply',Function.iterate_zero_apply]
    at h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

theorem lower_continuous {z w u : Wiener.Field a b}
    (h : Continuous z) (k : Continuous w) (q : Continuous u) (n : ∀ y, z y ≠ 0) :
    Continuous (fun y => nonlinear (z y) (w y) (u y)) := by
  have d : Continuous (fun y => speedScale (z y)) :=
    continuous_iff_continuousAt.mpr fun y =>
      (speedScale_smooth (n y)).continuousAt.comp h.continuousAt
  have v : Continuous (fun y => lowerTerm (w y / z y) (u y / z y)) := by
    have c : Continuous (fun z : ℂ × ℂ => lowerTerm z.1 z.2) := by
      unfold lowerTerm cubic
      fun_prop
    have b₁ : Continuous (fun y => w y / z y) := k.div h n
    have b₂ : Continuous (fun y => u y / z y) := q.div h n
    have cc := c.comp (b₁.prodMk b₂)
    simp only [Function.comp_def] at cc
    exact cc
  exact (Complex.continuous_ofReal.comp d).mul (((continuous_const (y:=Complex.I)).mul
    (Complex.continuous_ofReal.comp v)).mul h)

theorem geometric_velocity (d : SmoothInSpace a b 5 X)
    (n : ∀ t ∈ Icc a b, ∀ x, deriv (X t) x ≠ 0)
    (c : Continuous (base X G₀).tangent)
    (m : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun s => X s x) t)
    (z : ∀ (τ : Icc a b), (τ:ℝ) ∈ Ioo a b → ∀ x,
      Corrector.original (velocity X) (penalize (base X G₀) κ) (τ,x) = 0) :
    HasVelocity a b X := by
  let P := penalize (base X G₀) κ
  have k : ∀ q, P.z q ≠ 0 := fun q => n q.1 q.1.property q.2
  obtain ⟨u,v,w,r⟩ := SpatialTrace.derivatives d
  have f : Continuous P.z := u
  have g : Continuous (Corrector.coeff P) :=
    Complex.continuous_ofReal.comp (show Continuous (fun y => speedScale (P.z y)) from
      continuous_iff_continuousAt.mpr fun y =>
        (speedScale_smooth (k y)).continuousAt.comp f.continuousAt)
  have a₀ := f.inv₀ k
  have e : Continuous (Corrector.lower P) :=
    ((lower_continuous f v w k).sub (c.mul f)).sub
      (continuous_const.mul ((a₀.mul (Complex.continuous_conj.comp a₀)).mul v))
  refine ⟨-(Corrector.coeff P * P.z₄ + Corrector.lower P),((g.mul r).add e).neg,?_⟩
  intro τ i x
  apply (m _ i x).hasDerivAt.congr_deriv
  have y := z τ i x
  rw [Corrector.original,Pi.add_apply,Pi.add_apply,add_assoc,add_eq_zero_iff_eq_neg] at y
  exact y

end

/-! ## Closed-interval regularity of both comparison motions in their original gauges -/

section
open Wiener Evolution Frequency LongPeriod CellFourier Reconstruction Damped Terminal
open Modulation Release Orbit Macroscopic
variable {a b A B S C E F G J K L M r t x κ : ℝ} {N : ℤ} {j i : ℕ}
  {X Y Z H : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {f g : Wiener.Field a b}

open Comparison Corrector TraceSpace
variable {G₀ : Cylinder a b → ℝ} {u : Wiener.Field a b} {φ : ℝ → ℂ}
  {V : Offsets} {l : a ≤ b} {R : ℝ}

theorem fixed_trace (a b : ℝ) (h : ContDiff ℝ (j:ℕ∞ω) γ) :
    SpatialTrace j (fun p : Cylinder a b => γ p.2) :=
  ⟨fun _ => h,fun _ k => (h.continuous_iteratedDeriv _ (by exact_mod_cast k)).comp continuous_snd⟩

theorem shifted_trace (h : Phase γ) (w : Forward Z) (p : Admissible N 9 (V N) F G) :
    SmoothInSpace 0 S 5 (shifted γ Z V N) :=
  ((reference_smooth h w N S).trace 5).add (fixed_trace 0 S
    (p.regular.of_le (by norm_num)))

theorem spatial_difference (n : 0 < N) (d : SmoothInSpace a b 5 X)
    (p : ∀ t ∈ Icc a b, ContDiff ℝ 5 (Y t))
    (j : ∀ i ≤ 4, Cap N 1 (Damped.jet i (displacement (a:=a) (b:=b) X Y)) M) :
    SmoothInSpace a b 5 Y := by
  have w : Damped.Classical 5 (displacement (a:=a) (b:=b) X Y) :=
    fun τ => (p τ τ.property).sub (d.space τ)
  have e : Release.read (a:=a) (b:=b) Y =
      Release.read X + displacement X Y := by
    funext q
    exact (add_sub_cancel _ _).symm
  unfold SmoothInSpace
  rw [e]
  exact d.add (SpatialTrace.through_four n w j)

def InGauge (a b : ℝ) (X : ℝ → ℝ → ℂ) (κ : ℝ) (G : Cylinder a b → ℝ) :=
  ∀ (τ : Icc a b), (τ:ℝ) ∈ Ioo a b → ∀ x,
    Corrector.original (velocity X) (penalize (base X G) κ) (τ,x) = 0

theorem compared_trace (n : 0 < N) (d : SmoothInSpace a b 5 X)
    (p : Compared a b N 6 κ X Y M)
    (c : Continuous (base X G₀).tangent)
    (e : InGauge a b Y κ G₀) : RegularPiece a b 5 Y := by
  have q : SmoothInSpace a b 5 Y := spatial_difference n d
    (fun _ v => (p.space _ v).of_le (by norm_num))
    (fun i h => lower_cap (p.fourier i h) (by decide))
  exact ⟨q,geometric_velocity q p.speed c p.time e⟩

theorem nearby_trace (d : SmoothInSpace a b 5 X)
    (p : NearMotion a b 1 κ X Y M)
    (c : Continuous (base X G₀).tangent)
    (e : InGauge a b Y κ G₀) : RegularPiece a b 5 Y := by
  obtain ⟨_,r⟩ := p.high
  have q := spatial_difference (by decide : (0:ℤ)<1) d p.space r
  exact ⟨q,geometric_velocity q p.speed c p.time e⟩

end

/-! ## Preserve closed-slab regularity in the choice of both comparison solutions -/

section
open Wiener Evolution Frequency LongPeriod CellFourier Reconstruction Damped Terminal
open Modulation Release Orbit Macroscopic
variable {a b A B S C E F G J K L M r t x κ : ℝ} {N : ℤ} {j i : ℕ}
  {X Y Z H : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {f g : Wiener.Field a b}

open Comparison Corrector TraceSpace
variable {G₀ : Cylinder a b → ℝ} {u : Wiener.Field a b} {φ : ℝ → ℂ}
  {V : Offsets} {l : a ≤ b} {R : ℝ}

variable {ε : ℝ}

theorem choose_first {P : Comparison.Sequence} (h : Phase γ) (w : Forward Z)
    (p : Input γ Z S 6 P) (d₀ : ∀ᶠ N : ℤ in atTop, SmoothInSpace 0 S 5 (P N)) (l : 0 ≤ S) :
    ∃ C D η, 0 ≤ C ∧ 0 ≤ D ∧ 0 < η ∧
    ∀ᶠ N : ℤ in atTop, ∀ κ : ℝ, |κ| ≤ η →
      ∃ Y, RegularPiece 0 S 5 Y ∧ Compared 0 S N 6 κ (P N) Y (C*(N:ℝ)⁻¹+D*|κ|) := by
  obtain ⟨K,k,y⟩ := measured_bound h w p
  obtain ⟨B,o,u⟩ := measured_errors p
  obtain ⟨δ,H,g,m,z⟩ := uniform_correction (comparison_inverse h w S 6) k
  have a : 0 < K := zero_lt_one.trans_le k
  let η := min 1 (δ/(2*K^3))
  refine ⟨H*B,H*K^3,η,by positivity,by positivity,by unfold η; positivity,?_⟩
  filter_upwards [d₀,slab_ready p,y,u,Orbit.eventually_small B g,eventually_gt_atTop (0:ℤ)]
    with N q₀ r d e t n κ v
  have q : |κ| * (2*K^3) ≤ δ :=
    (le_div_iff₀ (by positivity)).mp (v.trans (min_le_right _ _))
  have e₀ : Cap N 6 (Corrector.coeff (measured γ Z P S N)-material (principalSpeed γ Z) N) δ :=
    e.2.enlarge (by linarith)
  have h₀ : B*(N:ℝ)⁻¹+|κ| * K^3 ≤ δ := by linarith
  rw [show H*B*(N:ℝ)⁻¹+H*K^3*|κ| = H*(B*(N:ℝ)⁻¹+|κ| * K^3) by ring]
  obtain ⟨u,y⟩ := z l Subset.rfl n (d.penalize (v.trans (min_le_left _ _))) e₀
    (penalty_price d rfl e.1 κ) h₀
  have b := y.compared r.1 n r.2.1 r.2.2
  have c : ∀ t ∈ Icc 0 S, ContDiff ℝ 4 (P N t) :=
    fun t i => (r.2.1 t i).of_le (by norm_num)
  exact ⟨_,compared_trace n q₀ b (field_regular n d.tangent).1 (y.exact c r.1),b⟩

theorem choose_last (s : 0 ≤ S) (h : Benchmark S X) (p : 0 < ε) :
    ∃ A η, 0 < A ∧ 0 < η ∧
      ∀ φ, Trace (φ-X 0) A → ∀ κ : ℝ, |κ| ≤ η →
      ∃ Y, Y 0 = φ ∧ RegularPiece 0 S 5 Y ∧ NearMotion 0 S 1 κ X Y ε := by
  obtain ⟨δ,v,d⟩ := h.thick
  obtain ⟨⟨K,k⟩,α,o,e⟩ := reference_parameters s v d h.cyclic
  obtain ⟨L,D,m,l,r,f,w⟩ := TraceSpace.uniform_trace s k.one o
  have z : Cap 1 4 (Corrector.original (velocity X) (Macroscopic.reference S X)) 0 :=
    h.exact.symm ▸ Wiener.Bound.zero 1 4 _
  let A := min m (ε/D)
  have a : 0 < A := lt_min f (div_pos p r)
  have j := zero_le_one.trans k.one
  obtain ⟨η,y,u⟩ := small_target a (pow_nonneg j 3)
  refine ⟨A,min 1 η,a,lt_min zero_lt_one y,?_⟩
  intro φ q κ b
  have g : 0+|κ| *K^3 ≤ A := by
    rw [zero_add,mul_comm]
    exact u κ (b.trans (min_le_right _ _))
  obtain ⟨B,i⟩ := q.high
  obtain ⟨R,t,Y,x⟩ := w s Subset.rfl (by decide : (0:ℤ) < 1)
    (k.penalize (b.trans (min_le_left _ _))) e a (min_le_left _ _)
    ((lower_cap (penalty_price k rfl z κ) (by decide : 1 ≤ 4)).enlarge g) q.low i
  refine ⟨_,(initial_placement x).trans (add_sub_cancel _ _),?_⟩
  have b₀ := h.regular
  have b₁ := deformed_motion x
    (fun a e y => (time_slice (b₀.smooth a (Ioo_subset_Icc_self e) y)).differentiableAt)
    (by decide) (zero_lt_one.trans_le t) (by linarith)
    (fun t u => Fourth.finite (smooth_slice (b₀.smooth t u)) 5)
    (fun t _ => by simpa using h.cyclic t)
  have a₁ : SmoothSlab 0 S X := b₀.smooth
  have a₂ := deformed_original (fun t u => Fourth.finite (smooth_slice (b₀.smooth t u)) 4) x
    (fun a u y => (time_slice (b₀.smooth a (Ioo_subset_Icc_self u) y)).differentiableAt)
  exact ⟨nearby_trace (a₁.trace 5) b₁ (field_regular (by decide) k.tangent).1 a₂,
    b₁.enlarge (by rw [mul_comm]; exact (le_div_iff₀ r).mp (min_le_right _ _))⟩

end

end Junction

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Junction.geometric_velocity
#print axioms MigrationGeometry.Carrier.Junction.compared_trace
#print axioms MigrationGeometry.Carrier.Junction.nearby_trace
#print axioms MigrationGeometry.Carrier.Junction.choose_first
#print axioms MigrationGeometry.Carrier.Junction.choose_last
