import Migration.Carrier.WaveFlow.SlowPatch

/-! # Uniform estimates for all slow and fast spatial derivatives -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace WaveFlow

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Slow
open Auxiliary

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ × ℝ → E} {K : Set ℝ} {δ : ℝ}

def horizontal (j : ℕ) (f : ℝ × ℝ → E) (z : ℝ × ℝ) :=
  iteratedDeriv j (fun x => f (z.1,x)) z.2

theorem right_partial (h : DifferentiableAt ℝ f (a,x)) :
    deriv (fun y => f (a,y)) x = fderiv ℝ f (a,x) (0,1) :=
  (h.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x a).prodMk (hasDerivAt_id' x))).deriv

theorem left_partial (h : DifferentiableAt ℝ f (a,x)) :
    HasDerivAt (fun y => f (y,x)) (fderiv ℝ f (a,x) (1,0)) a :=
  h.hasFDerivAt.comp_hasDerivAt a ((hasDerivAt_id' a).prodMk (hasDerivAt_const a x))

theorem horizontal_smooth (j : ℕ) {z : ℝ × ℝ} (h : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (horizontal j f) z := by
  induction j with
  | zero => rw [show horizontal 0 f = f from funext fun z => by simp [horizontal]]
            exact h
  | succ j ih =>
    have g : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (horizontal j f) y (0,1)) z :=
      (ih.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffAt_const
    apply g.congr_of_eventuallyEq
    filter_upwards [(ih.of_le (by simp : (1:ℕ∞ω)≤∞)).eventually (by simp)] with y hy
    unfold horizontal
    rw [iteratedDeriv_succ]
    exact right_partial (hy.differentiableAt one_ne_zero)

theorem linear_size (k : IsCompact K) (d : 0<δ)
    (h : ∀ a : ℝ, |a|≤δ → ∀ x ∈ K, ContDiffAt ℝ ∞ f (a,x))
    (e : ∀ x, f (0,x) = 0) :
    ∃ C : ℝ, 0<C ∧ ∀ a : ℝ, |a|≤δ → ∀ x ∈ K, ‖f (a,x)‖ ≤ C * |a| := by
  have cp : ContinuousOn (fun y => fderiv ℝ f y (1,0)) (Icc (-δ) δ ×ˢ K) := by
    rintro ⟨t,x⟩ hy
    have i := h t (abs_le.mpr hy.1) x hy.2
    exact ((i.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply
      (contDiffAt_const (c:=((1,0):ℝ×ℝ)))).continuousAt.continuousWithinAt
  obtain ⟨C,m⟩ := (isCompact_Icc.prod k).exists_bound_of_continuousOn cp
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right ..),fun a ha x hx => ?_⟩
  have u (t : ℝ) (ht : t ∈ Icc (-δ) δ) :=
    left_partial ((h t (abs_le.mpr ht) x hx).differentiableAt (by simp))
  have w := (convex_Icc (-δ) δ).norm_image_sub_le_of_norm_deriv_le
    (f:=fun y => f (y,x)) (C:=max C 1)
    (fun t ht => (u t ht).differentiableAt)
    (fun t ht => by rw [(u t ht).deriv]; exact (m (t,x) ⟨ht,hx⟩).trans (le_max_left ..))
    (abs_le.mp (show |(0:ℝ)|≤δ by simpa using d.le)) (abs_le.mp ha)
  simpa only [e,sub_zero,Real.norm_eq_abs] using w

theorem slow_size (k : IsCompact K) (d : 0<δ)
    (h : ∀ a : ℝ, |a|≤δ → ∀ x ∈ K, ContDiffAt ℝ ∞ f (a,x))
    (e : ∀ x, f (0,x) = 0) (j : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ a : ℝ, |a|≤δ → ∀ x ∈ K, ‖horizontal j f (a,x)‖ ≤ C*|a| := by
  apply linear_size k d (fun a ha x hx => horizontal_smooth j (h a ha x hx))
  intro x
  simp [horizontal,e]

end
end Slow

end

/-! ## All slow and fast spatial derivatives of both corrections decay uniformly -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
namespace Slow
open Auxiliary

theorem iterated_linear {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {f : ℝ → E} (d : ContDiffAt ℝ ∞ f x) (j : ℕ) :
    iteratedDeriv j (fun y => L (f y)) x = L (iteratedDeriv j f x) := by
  induction j generalizing f with
  | zero => rw [iteratedDeriv_zero,iteratedDeriv_zero]
  | succ j ih =>
    have k : deriv (fun y => L (f y)) =ᶠ[𝓝 x] fun y => L (deriv f y) := by
      filter_upwards [(d.of_le (by simp : (1:ℕ∞ω)≤∞)).eventually (by simp)] with y e
      exact (L.hasFDerivAt.comp_hasDerivAt y (e.differentiableAt one_ne_zero).hasDerivAt).deriv
    rw [iteratedDeriv_succ',iteratedDeriv_succ',k.iteratedDeriv_eq]
    exact ih (d.derivWithin (by simp))

def Mixed (f : ℝ × ℝ → Waves) (K : Set ℝ) (δ : ℝ) : Prop :=
  ∀ j : ℕ, ∃ C : ℝ, 0<C ∧ ∀ l : ℝ, |l|≤δ → ∀ x ∈ K, ∀ r : ℝ, r≤0 → ∀ k : ℕ, ∀ y : ℝ,
    |iteratedDeriv j (fun q => iteratedDeriv k (val (f (l,q)) r) y) x| ≤
      Real.exp (r/2) * k.factorial * (C * |l|)

theorem mixed_bound {f : ℝ × ℝ → Waves} {K : Set ℝ} {δ : ℝ}
    (b : IsCompact K) (p : 0<δ)
    (h : ∀ l : ℝ, |l|≤δ → ∀ x ∈ K, ContDiffAt ℝ ∞ f (l,x))
    (e : ∀ x, f (0,x) = 0) : Mixed f K δ := by
  intro j
  obtain ⟨C,u,m⟩ := slow_size b p h e j
  refine ⟨C,u,fun l hl x hx r hr k y => ?_⟩
  have d : ContDiffAt ℝ ∞ (fun q => f (l,q)) x :=
    (h l hl x hx).comp x (f:=fun q => (l,q)) (contDiffAt_const.prodMk contDiffAt_id)
  have a : (fun q => iteratedDeriv k (val (f (l,q)) r) y) =
      fun q => jet k (-r) y (f (l,q)) := by
    funext q
    unfold val
    rw [view_jet]
  rw [a,iterated_linear (jet k (-r) y) d]
  apply (jet_bound ..).trans
  rw [fall_eq (neg_nonneg.mpr hr),neg_neg]
  exact mul_le_mul_of_nonneg_left (m l hl x hx) (by positivity)

def firstHeight (U : Pattern.Args → Correction) (D β : ℝ → ℝ) (z : ℝ × ℝ) :=
  height (change U D β z)

def firstDensity (A : Pattern) (U : Pattern.Args → Correction)
    (D β : ℝ → ℝ) (z : ℝ × ℝ) :=
  dv (packet A D β z) (change U D β z)

namespace Run
variable {A : Pattern} {D β : ℝ → ℝ} {U : Pattern.Args → Correction} {K : Set ℝ}
  {δ l : ℝ} (h : Run A D β U K δ)

include h

theorem mixed_height : Mixed (firstHeight U D β) K δ := by
  apply mixed_bound h.compact h.pos
  · exact fun _ hl _ hx => Law.heat.run.contDiff.contDiffAt.comp _ (h.smooth hl hx).1.fst
  intro x
  simp only [firstHeight,height,(h.at_zero x).1,Prod.fst_zero,map_zero]

theorem mixed_density : Mixed (firstDensity A U D β) K δ := by
  apply mixed_bound h.compact h.pos
  · intro l hl x hx
    obtain ⟨u,v⟩ := h.smooth hl hx
    have b := contDiffAt_pi.mp v 8
    exact (density.contDiff.contDiffAt.comp _ u.snd.fst).sub
      (Law.reverse.run.contDiff.contDiffAt.comp _ b)
  intro x
  simp [firstDensity,dv,(h.at_zero x).1,(h.at_zero x).2]

end Run
end Slow

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.slow_size
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.horizontal_smooth
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Run.mixed_height
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Run.mixed_density
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.iterated_linear
