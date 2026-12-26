import SolitonClassification.NearMinimum.CompactJetControl

/-! # Vanishing normalized changes of lifted phase and turn -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Spiral PhaseOrder
namespace Cubic

open Spiral.Frame
variable {v : Vector4} {σ τ q x y a t b S T K C ε : ℝ}
variable {d r s A B : ℕ → ℝ} {l m : ℕ → Launch} {φ : ℕ → ℕ}
variable {F G : ℕ → ℝ → ℝ}

theorem recover_coord {H : ℝ → ℝ} (i : Tendsto r atTop (𝓝 x)) (j : Tendsto s atTop (𝓝 x))
    (v : Vary d (fun n => H (r n)) (fun n => H (s n)) y 0)
    (h : HasStrictDerivAt H a x) (p : a≠0) : Vary d r s x 0 := by
  have z := tendsto_nhds_unique v.left (h.hasDerivAt.continuousAt.tendsto.comp i)
  subst y
  have u := h.eventually_left_inverse p
  have w := v.apply_real (h.to_localInverse p)
  rw [zero_mul,u.self_of_nhds] at w
  exact w.congr (i.eventually u) (j.eventually u)

theorem oval_recover {u w : ℝ} (h : σ^2=1)
    (i : Tendsto r atTop (𝓝 x)) (j : Tendsto s atTop (𝓝 x))
    (k : Vary d (fun n => σ*√2*M (r n)) (fun n => σ*√2*M (s n)) u 0)
    (l : Vary d (fun n => σ*V (r n)) (fun n => σ*V (s n)) w 0) :
    Vary d r s x 0 := by
  have p : σ≠0 := by intro z; norm_num [z] at h
  by_cases e : V x=0
  · have f : M x≠0 := by
      intro z
      have b := oval x
      norm_num [z,e] at b
    have a : HasStrictDerivAt V (-2*M x^3) x :=
      hasStrictDerivAt_of_hasDerivAt_of_continuousAt (f':=fun t => -2*M t^3)
        (Eventually.of_forall V_d) (continuous_const.mul (M_c.pow 3)).continuousAt
    exact recover_coord (H:=fun t => σ*V t) i j l (a.const_mul σ)
      (mul_ne_zero p (mul_ne_zero (by norm_num) (pow_ne_zero _ f)))
  have a : HasStrictDerivAt M (V x) x :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt (Eventually.of_forall M_d) V_c.continuousAt
  exact recover_coord (H:=fun t => σ*√2*M t) i j k (a.const_mul _)
    (mul_ne_zero (mul_ne_zero p (by positivity)) e)

end Cubic

end

/-! ## Compact domains and the first value of the lifted phase -/

section
open Spiral PhaseOrder
namespace Cubic

open Spiral.Frame
variable {v : Vector4} {σ τ q x y a t b S T K C ε : ℝ}
variable {d r s A B : ℕ → ℝ} {l m : ℕ → Launch} {φ : ℕ → ℕ}
variable {F G : ℕ → ℝ → ℝ}

def Active (l : ℕ → Launch) (σ : ℝ) (F : ℕ → ℝ → ℝ) :=
  ∀ T, ∀ᶠ n in atTop, Lift (l n) σ T (F n)

theorem Lift.restrict {l : Launch} {F : ℝ → ℝ} (h : Lift l σ T F) (p : S≤T) :
    Lift l σ S F :=
  ⟨h.sign,h.real,h.unit,h.init,fun _ i => h.mag _ (Icc_subset_Icc_right p i),
    fun _ i => h.head _ (Icc_subset_Icc_right p i),
    fun _ i => h.tail _ (Icc_subset_Icc_right p i),
    fun _ i => h.derivative _ (Icc_subset_Icc_right p i)⟩

theorem Active.sub (f : Active l σ F) (i : Tendsto φ atTop atTop) :
    Active (l ∘ φ) σ (F ∘ φ) := fun T => i.eventually (f T)

theorem Active.zero (f : Active l σ F) (p : 0<mag v)
    (i : Tendsto (fun n => (l n).curve 0) atTop (𝓝 v)) :
    Tendsto (fun n => F n 0) atTop (𝓝 (first σ v)) := by
  refine ((Smooth.first p σ).tendsto.comp i).congr' ?_
  filter_upwards [f 0] with n e
  simp only [Function.comp_apply,Launch.start,e.init]

theorem Companion.phase_zero (h : Companion d l m σ v)
    (f : Active l σ F) (g : Active m σ G) :
    Vary d (fun n => F n 0) (fun n => G n 0) (first σ v) 0 := by
  have i : Vary d (fun n => (l n).curve 0) (fun n => (m n).curve 0) (ice v 0) 0 :=
    h.jets (r:=fun _ => 0) tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl)
  have p := h.cold.pos (t:=0) le_rfl
  rw [ice,travel_zero] at i p
  refine oval_recover (u:=Frame.shape v) (w:=Frame.slope v) h.cold.sq
    (f.zero p i.left) (g.zero p i.right) ?_ ?_
  · refine (smooth_zero i (Smooth.height p)).congr ?_ ?_
    · exact (f 0).mono (fun _ x => x.head _ (by simp))
    exact (g 0).mono (fun _ x => x.head _ (by simp))
  refine (smooth_zero i (Smooth.incline p)).congr ?_ ?_
  · exact (f 0).mono (fun _ x => x.tail _ (by simp))
  exact (g 0).mono (fun _ x => x.tail _ (by simp))

end Cubic

end

/-! ## Uniform control of primitives even at moving endpoints -/

section
open Spiral PhaseOrder
namespace Cubic

open Spiral.Frame
variable {v : Vector4} {σ τ q x y a t b S T K C ε : ℝ}
variable {d r s A B : ℕ → ℝ} {l m : ℕ → Launch} {φ : ℕ → ℕ}
variable {F G : ℕ → ℝ → ℝ}

def Fading (F : ℕ → ℝ → ℝ) :=
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ r : ℕ → ℝ, (∀ n, 0≤r n) →
    ∀ x, 0≤x → Tendsto r atTop (𝓝 x) → Tendsto (fun n => F (φ n) (r n)) atTop (𝓝 0)

theorem Fading.small (h : Fading F) (T : ℝ) (p : 0<ε) :
    ∀ᶠ n in atTop, ∀ t∈Icc 0 T, |F n t|≤ε := by
  refine Passage.Compare.uniformly_small (u:=fun n t => |F n t|) p ?_
  intro φ i r j x y k
  simpa only [abs_zero] using (h φ i r (fun n => (j n).1) x y.1 k).abs

theorem Fading.change (h : Fading G)
    (g : ∀ᶠ n in atTop, ∀ y∈Icc 0 T, HasDerivAt (F n) (G n y) y)
    (m : ∀ᶠ n in atTop, r n∈Icc 0 T) :
    Tendsto (fun n => F n (r n)-F n 0) atTop (𝓝 0) := by
  obtain ⟨n,a⟩ := m.exists
  have p := a.1.trans a.2
  apply Metric.tendsto_nhds.mpr
  intro ε v
  have i : 0<T+1 := by linarith
  have j := div_pos v i
  filter_upwards [h.small T j,g,m] with n t d c
  rw [Real.dist_eq,sub_zero]
  have b := Ray.travel (f:=F n) (C:=ε/(T+1)) c.1 (by
    intro s e
    have k := Icc_subset_Icc_right c.2 e
    exact ⟨_,d _ k,t _ k⟩)
  exact b.trans_lt ((mul_lt_mul_of_pos_left (show r n-0<T+1 by linarith only [c.2]) j).trans_eq
    (div_mul_cancel₀ _ i.ne'))

theorem Fading.primitive (h : Fading G)
    (g : ∀ᶠ n in atTop, ∀ y∈Icc 0 T, HasDerivAt (F n) (G n y) y)
    (i : Tendsto (fun n => F n 0) atTop (𝓝 0))
    (m : ∀ᶠ n in atTop, r n∈Icc 0 T) :
    Tendsto (fun n => F n (r n)) atTop (𝓝 0) := by
  simpa only [sub_add_cancel,add_zero] using (h.change g m).add i

end Cubic

end

/-! ## Vanishing normalized differences of phase and tangent turn -/

section
open Spiral PhaseOrder
namespace Cubic

open Spiral.Frame
variable {v : Vector4} {σ τ q x y a t b S T K C ε : ℝ}
variable {d r s A B : ℕ → ℝ} {l m : ℕ → Launch} {φ : ℕ → ℕ}
variable {F G : ℕ → ℝ → ℝ}

def sep (d : ℕ → ℝ) (F G : ℕ → ℝ → ℝ) (n : ℕ) (y : ℝ) := (G n y-F n y)/d n

namespace Companion
variable (h : Companion d l m σ v)
include h

theorem obs {H : Vector4 → ℝ} (i : ∀ z, 0<mag z → ContDiffAt ℝ 1 H z) :
    Fading (sep d (fun n y => H ((l n).curve y)) (fun n y => H ((m n).curve y))) := by
  intro φ a r j x b u
  have k := (h.sub a.tendsto_atTop).jets u (Eventually.of_forall j)
  exact (smooth_zero k (i _ (h.cold.pos b))).real

theorem phase (f : Active l σ F) (g : Active m σ G)
    (i : ∀ᶠ n in atTop, r n∈Icc 0 T) :
    Tendsto (fun n => (G n (r n)-F n (r n))/d n) atTop (𝓝 0) := by
  refine (h.obs (fun _ => Smooth.speed)).primitive (F:=sep d F G) ?_
    (h.phase_zero f g).real i
  filter_upwards [f T,g T] with n a b y j
  exact ((b.derivative _ j).sub (a.derivative _ j)).div_const _

theorem angle (i : ∀ᶠ n in atTop, r n∈Icc 0 T) :
    Tendsto (fun n => ((m n).integral (r n)-(l n).integral (r n))/d n) atTop (𝓝 0) := by
  refine (h.obs (H:=fun z => z 0) (by intros;fun_prop)).primitive
    (F:=sep d (fun n => (l n).integral) (fun n => (m n).integral)) ?_ ?_ i
  · exact Eventually.of_forall fun n y _ =>
      (((m n).integral_d y).sub ((l n).integral_d y)).div_const _
  simp [sep,Launch.integral_zero]

end Companion
end Cubic

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.oval_recover
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Companion.phase_zero
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Fading.primitive
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Companion.phase
#print axioms ClosedSimilarity.Limits.NearMinimum.Cubic.Companion.angle
