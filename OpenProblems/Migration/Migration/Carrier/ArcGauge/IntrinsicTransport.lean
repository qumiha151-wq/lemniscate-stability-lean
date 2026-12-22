import Migration.Carrier.ArcGauge.BalancedMotion

/-! # Invariance of bending force and preservation of spatial regularity -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace ArcGauge

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

variable (d : Immersion a b X) (h : t ∈ Icc a b) (r : ℝ)
include d h

theorem undo_left (x : ℝ) :
    parameter (X t) r (coordinate (X t) x-r) = x := by
  rw [parameter,sub_add_cancel]
  exact label_coord d h x

theorem undo_right (x : ℝ) :
    coordinate (X t) (parameter (X t) r x) - r = x := by
  rw [show coordinate (X t) (parameter (X t) r x) = x+r from coord_label d h _,add_sub_cancel_right]

/-- Pullback of an arclength derivative. The inverse allows total derivatives here. -/
theorem pull_arc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    Flow.arcDerivative (select (X t) r) (f ∘ parameter (X t) r) =
      Flow.arcDerivative (X t) f ∘ parameter (X t) r := by
  funext x
  let p := parameter (X t) r
  let u := fun z => coordinate (X t) z - r
  simp only [Function.comp_apply, Flow.arcDerivative,select_speed d h]
  by_cases e : DifferentiableAt ℝ f (p x)
  · rw [(e.hasDerivAt.scomp x (parameter_d d h r x)).deriv,inv_div,smul_smul,
      div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ (stretch_pos d h).ne',one_mul]
  have bad : ¬ DifferentiableAt ℝ (f ∘ p) x := by
    intro k
    apply e
    have l : DifferentiableAt ℝ (f ∘ p) (u (p x)) := by
      rw [show u (p x) = x from undo_right d h r x]
      exact k
    have m : (f ∘ p) ∘ u = f :=
      funext fun z => congrArg f (undo_left d h r z)
    rw [← m]
    exact l.comp _ ((coord_x d h (p x)).sub_const r).differentiableAt
  rw [deriv_zero_of_not_differentiableAt bad,deriv_zero_of_not_differentiableAt e,
    smul_zero,smul_zero]

omit d h in
theorem bend_intrinsic (γ : ℝ → ℂ) (x : ℝ) :
    Flow.curvature γ x =
      (conj (Flow.tangent γ x) * Flow.arcDerivative γ (Flow.tangent γ) x).im := by
  rw [Flow.curvature,Flow.arcDerivative,Complex.real_smul,mul_left_comm,
    div_eq_inv_mul]
  simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero]

theorem pull_tangent :
    Flow.tangent (select (X t) r) = Flow.tangent (X t) ∘ parameter (X t) r :=
  funext (select_tangent d h r)

theorem pull_bend :
    Flow.curvature (select (X t) r) = Flow.curvature (X t) ∘ parameter (X t) r := by
  funext x
  rw [bend_intrinsic,pull_tangent d h,pull_arc d h,Function.comp_apply,
    Function.comp_apply,Function.comp_apply,bend_intrinsic]

theorem pull_gradient :
    Flow.curvatureGradient (select (X t) r) =
      Flow.curvatureGradient (X t) ∘ parameter (X t) r := by
  rw [Flow.curvatureGradient,pull_bend d h,pull_arc d h]
  rfl

theorem pull_second :
    Flow.curvatureSecond (select (X t) r) =
      Flow.curvatureSecond (X t) ∘ parameter (X t) r := by
  rw [Flow.curvatureSecond,pull_gradient d h,pull_arc d h]
  rfl

theorem pull_force :
    Flow.force (select (X t) r) = Flow.force (X t) ∘ parameter (X t) r := by
  funext x
  rw [Flow.force,pull_second d h,pull_bend d h]
  rfl

theorem pull_speed (κ : ℝ) :
    normalSpeed κ (select (X t) r) = normalSpeed κ (X t) ∘ parameter (X t) r := by
  funext x
  rw [normalSpeed,pull_force d h,pull_bend d h]
  rfl

end

/-! ## Spatial differentiation on a closed time cylinder -/

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : ℝ → ℝ → E} {u : ℝ → ℝ → F} {p : ℝ → ℝ → ℝ} {i j : ℕ}

/-- Joint spatial regularity, allowing real labels and Banach-valued fields. -/
structure Slab (a b : ℝ) (j : ℕ) (f : ℝ → ℝ → E) : Prop where
  slices : ∀ t ∈ Icc a b, ContDiff ℝ j (f t)
  joint : ∀ i ≤ j, Continuous (family a b fun t => iteratedDeriv i (f t))

theorem slab_equiv : Slab a b j X ↔ SmoothInSpace a b j X :=
  ⟨fun h => ⟨fun t => h.slices _ t.property,h.joint⟩,
    fun h => ⟨fun t e => h.space ⟨t,e⟩,h.joint⟩⟩

theorem Slab.lower (l : Slab a b j f) (h : i ≤ j) : Slab a b i f :=
  ⟨fun t k => (l.slices t k).of_le (by exact_mod_cast h),fun _ e => l.joint _ (e.trans h)⟩

theorem Slab.cont (l : Slab a b j f) : Continuous (family a b f) := by
  simpa only [iteratedDeriv_zero] using l.joint 0 (Nat.zero_le _)

theorem slab_zero (c : Continuous (family a b f)) : Slab a b 0 f := by
  refine ⟨fun t h => ?_,fun i e => ?_⟩
  · rw [Nat.cast_zero,contDiff_zero]
    exact at_slice c h
  rw [Nat.eq_zero_of_le_zero e]
  simpa only [iteratedDeriv_zero] using c

theorem Slab.partial (l : Slab a b (j+1) f) :
    Slab a b j (fun t => deriv (f t)) := by
  refine ⟨fun t h => ?_,fun i e => ?_⟩
  · have k := l.slices t h
    rw [Nat.cast_succ,contDiff_succ_iff_deriv] at k
    exact k.2.2
  simpa only [iteratedDeriv_succ'] using l.joint (i+1) (Nat.succ_le_succ e)

theorem Slab.d (l : Slab a b (j+1) f) (h : t ∈ Icc a b) (x : ℝ) :
    HasDerivAt (f t) (deriv (f t) x) x :=
  ((l.slices t h).differentiable (by simp) x).hasDerivAt

theorem slab_succ (c : Continuous (family a b f))
    (d : ∀ t ∈ Icc a b, ∀ x, HasDerivAt (f t) (g t x) x)
    (v : Slab a b j g) : Slab a b (j+1) f := by
  have e : ∀ t ∈ Icc a b, deriv (f t) = g t :=
    fun t h => funext fun x => (d t h x).deriv
  refine ⟨fun t h => ?_,?_⟩
  · rw [Nat.cast_succ,contDiff_succ_iff_deriv,e t h]
    exact ⟨fun x => (d t h x).differentiableAt,by simp,v.slices _ h⟩
  rintro (_|i) k
  · simpa only [iteratedDeriv_zero] using c
  have w : family a b (fun t => iteratedDeriv (i+1) (f t)) =
      family a b (fun t => iteratedDeriv i (g t)) := by
    funext y
    simp only [family,iteratedDeriv_succ',e _ y.1.property]
  rw [w]
  exact v.joint _ (Nat.le_of_succ_le_succ k)

theorem Slab.add (l : Slab a b j f) (h : Slab a b j g) :
    Slab a b j (fun t x => f t x + g t x) := by
  induction j generalizing f g with
  | zero => exact slab_zero (l.cont.add h.cont)
  | succ j ih =>
    exact slab_succ (g:=fun t x => deriv (f t) x + deriv (g t) x) (l.cont.add h.cont)
      (fun _ e x => (l.d e x).add (h.d e x)) (ih l.partial h.partial)

theorem Slab.pair (l : Slab a b j f) (h : Slab a b j u) :
    Slab a b j (fun t x => (f t x,u t x)) := by
  induction j generalizing f u with
  | zero => exact slab_zero (l.cont.prodMk h.cont)
  | succ j ih =>
    exact slab_succ (g:=fun t x => (deriv (f t) x,deriv (u t) x)) (l.cont.prodMk h.cont)
      (fun _ e x => (l.d e x).prodMk (h.d e x)) (ih l.partial h.partial)

end

/-! ## Local smooth maps and moving spatial arguments -/

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : ℝ → ℝ → E} {u : ℝ → ℝ → F} {p : ℝ → ℝ → ℝ} {i j : ℕ}

theorem Slab.apply_linear {L : ℝ → ℝ → E →L[ℝ] F} (l : Slab a b j L)
    (h : Slab a b j f) : Slab a b j (fun t x => L t x (f t x)) := by
  induction j generalizing f L with
  | zero => exact slab_zero (l.cont.clm_apply h.cont)
  | succ j ih =>
    exact slab_succ (g:=fun t x => deriv (L t) x (f t x) + L t x (deriv (f t) x))
      (l.cont.clm_apply h.cont) (fun _ e x => (l.d e x).clm_apply (h.d e x))
      ((ih l.partial (h.lower (Nat.le_succ j))).add (ih (l.lower (Nat.le_succ j)) h.partial))

theorem Slab.map {H : E → F} (l : Slab a b j f)
    (h : ∀ t ∈ Icc a b, ∀ x, ContDiffAt ℝ j H (f t x)) :
    Slab a b j (fun t x => H (f t x)) := by
  have c : Continuous (family a b fun t x => H (f t x)) :=
    continuous_iff_continuousAt.mpr fun y => (h _ y.1.property y.2).continuousAt.comp
      (f:=family a b f) l.cont.continuousAt
  induction j generalizing F H with
  | zero => exact slab_zero c
  | succ j ih =>
    have w : ∀ t ∈ Icc a b, ∀ x, ContDiffAt ℝ j (fderiv ℝ H) (f t x) :=
      fun t e x => (h t e x).fderiv_right (by simp)
    have k := ih (l.lower (Nat.le_succ j)) w
      (continuous_iff_continuousAt.mpr fun y => (w _ y.1.property y.2).continuousAt.comp
        (f:=family a b f) l.cont.continuousAt)
    apply slab_succ c _ (k.apply_linear l.partial)
    intro t e x
    exact ((h t e x).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x (l.d e x)

theorem Slab.smul (l : Slab a b j p) (h : Slab a b j f) :
    Slab a b j (fun t x => p t x • f t x) :=
  (l.pair h).map (H:=fun q => q.1 • q.2)
    (fun _ _ _ => contDiffAt_fst.smul contDiffAt_snd)

theorem Slab.reindex (l : Slab a b j f) (h : Slab a b j p) :
    Slab a b j (fun t x => f t (p t x)) := by
  induction j generalizing f p with
  | zero => exact slab_zero (reindex_cont l.cont h.cont)
  | succ j ih =>
    apply slab_succ (reindex_cont l.cont h.cont) _
      (h.partial.smul (ih l.partial (h.lower (Nat.le_succ j))))
    exact fun _ e x => (l.d e _).scomp x (h.d e x)

end

/-! ## No loss of spatial derivatives under arclength transport -/

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : ℝ → ℝ → E} {u : ℝ → ℝ → F} {p : ℝ → ℝ → ℝ} {i j : ℕ}

theorem slab_fixed {v : ℝ → E} (h : Continuous fun s : Icc a b => v s) :
    Slab a b j (fun t _ => v t) := by
  refine ⟨fun _ _ => contDiff_const,fun i _ => ?_⟩
  by_cases e : i = 0
  · simpa only [e,iteratedDeriv_zero] using
      (show Continuous (family a b fun t _ => v t) from h.comp continuous_fst)
  have k : family a b (fun t => iteratedDeriv i fun _ : ℝ => v t) =
      fun _ => (0:E) := by
    funext y
    simp only [family,iteratedDeriv_const,if_neg e]
  rw [k]
  exact continuous_const

variable {w : ℝ → ℝ}

theorem rate_slab (d : Immersion a b X) (s : Slab a b (j+1) X) :
    Slab a b j (fun t x => (Flow.speed (X t) x / stretch (X t))⁻¹) := by
  have c := s.partial.pair (slab_fixed (v:=fun t => stretch (X t)) (stretch_cont d))
  apply c.map (H:=fun y => (‖y.1‖/y.2)⁻¹)
  intro t h x
  exact ((contDiffAt_fst.norm ℝ (d.speed t h x)).div contDiffAt_snd
    (stretch_pos d h).ne').inv (coord_pos d h x).ne'

theorem parameter_slab (d : Immersion a b X) (v : Continuous w) (s : Slab a b j X) :
    Slab a b j (fun t => parameter (X t) (w t)) := by
  induction j with
  | zero => exact slab_zero (parameter_cont d v)
  | succ j ih =>
    exact slab_succ (parameter_cont d v) (fun _ h => parameter_d d h _)
      ((rate_slab d s).reindex (ih (s.lower (Nat.le_succ j))))

theorem transport_slab (d : Immersion a b X) (v : Continuous w)
    (s : SmoothInSpace a b j X) : SmoothInSpace a b j (transport X w) := by
  have h := slab_equiv.mpr s
  exact slab_equiv.mp (h.reindex (parameter_slab d v h))

theorem transport_immersion (d : Immersion a b X) (v : Continuous w) :
    Immersion a b (transport X w) := by
  refine ⟨transport_slab d v d.spatial,fun t h => select_cycle d h _,?_⟩
  intro t h x
  apply norm_ne_zero_iff.mp
  change Flow.speed (select (X t) (w t)) x ≠ 0
  rw [select_speed d h]
  exact (stretch_pos d h).ne'

end

end ArcGauge

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.ArcGauge.pull_arc
#print axioms MigrationGeometry.Carrier.ArcGauge.pull_bend
#print axioms MigrationGeometry.Carrier.ArcGauge.pull_force
#print axioms MigrationGeometry.Carrier.ArcGauge.slab_succ
#print axioms MigrationGeometry.Carrier.ArcGauge.Slab.map
#print axioms MigrationGeometry.Carrier.ArcGauge.Slab.reindex
#print axioms MigrationGeometry.Carrier.ArcGauge.parameter_slab
#print axioms MigrationGeometry.Carrier.ArcGauge.transport_slab
#print axioms MigrationGeometry.Carrier.ArcGauge.transport_immersion
