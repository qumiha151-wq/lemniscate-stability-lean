import Migration.Carrier.WaveFlow.CubicTranslation

/-! # Uniform velocity, displacement and lower bounds for the nonlinear periodic graph -/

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
open Drift
namespace Graph

def average (a : ℝ) (H : Waves) (t : ℝ) := Drift.avg (2*π) (height a H t)

theorem average_deriv (a : ℝ) (H : Waves) (ht : 0<t) :
    HasDerivAt (average a H) (a^3*mean H t) t := by
  let w := path (a^2) H
  let g := fun t x => a^3*view t x H - a*jet 4 t x w
  have d (s : ℝ) (hs : 0<s) (x : ℝ) :
      HasDerivAt (fun y => height a H y x) (g s x) s := by
    apply (((Law.beam.profile_time (by decide) (a^2) H 0 x hs).const_mul a).add_const
      (a^3*shift H)).congr_deriv
    change a * (a^2*view s x H - 1*jet 4 s x w) = a^3*view s x H - a*jet 4 s x w
    ring
  have c : Continuous (fun p : ℝ × ℝ => height a H p.1 p.2) :=
    (continuous_const.mul (joint_jet 0 w)).add continuous_const
  have cg : Continuous (fun p : ℝ × ℝ => g p.1 p.2) :=
    (continuous_const.mul (joint_jet 0 H)).sub (continuous_const.mul (joint_jet 4 w))
  apply (avg_deriv (f:=height a H) (df:=g) cycle_pos ht c cg d).congr_deriv
  rw [mean,←avg_smul]
  have h : Continuous (fun y => a^3 * view t y H) := continuous_const.mul (slice_jet 0 H t)
  apply avg_flux (flux:=fun y => -a * jet 3 t y w)
    (h.sub (continuous_const.mul (slice_jet 4 w t))) h
  · intro x
    apply ((jet_deriv 3 t x w).const_mul (-a)).congr_deriv
    change -a * jet 4 t x w = a^3*view t x H - a*jet 4 t x w - a^3*view t x H
    ring
  rw [jet_cycle]

theorem average_limit (a : ℝ) (H : Waves) :
    Tendsto (average a H) atTop (𝓝 (a^3 * shift H)) := by
  have e : average a H = fun t => a * mean (path (a^2) H) t + a^3 * shift H := by
    funext t
    unfold average height mean
    have d : Continuous (fun x => a * view t x (path (a^2) H)) :=
      continuous_const.mul (slice_jet 0 _ _)
    rw [Drift.avg,intervalIntegral.integral_add
      (d.intervalIntegrable ..)
      (continuous_const.intervalIntegrable ..),mul_add,←Drift.avg,←Drift.avg,
      avg_const cycle_pos,avg_smul]
  rw [e]
  simpa only [mul_zero,zero_add] using
    ((mean_limit (path (a^2) H)).const_mul a).add_const (a^3*shift H)

theorem average_error (a : ℝ) (H : Waves) (ht : 0<t) :
    |deriv (average a H) t + 3/2*a^3*Real.exp (-18*t)| ≤
      |a|^3 * (fall t * ‖H-source 0 0‖) := by
  rw [(average_deriv a H ht).deriv]
  have e : a^3 * mean H t + 3/2*a^3*Real.exp (-18*t) =
      a^3 * (mean H t - mean (source 0 0) t) := by
    rw [cubic_rate ht.le]
    ring
  rw [e,abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_left (mean_error ..) (by positivity)

theorem height_error (a : ℝ) (H : Waves) (t x : ℝ) :
    |height a H t x + a^3/12| ≤
      |a| * (fall t * ‖path (a^2) H‖) + |a|^3 * (2 * ‖H-source 0 0‖) := by
  have e : height a H t x + a^3/12 =
      a * view t x (path (a^2) H) + a^3 * (shift H - shift (source 0 0)) := by
    rw [height,cubic_shift]
    ring
  rw [e]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_pow]
  exact add_le_add (mul_le_mul_of_nonneg_left (view_bound ..) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (shift_error ..) (by positivity))

end Graph

end

/-! ## Fifth order uniform remainder and the height floor on every amplitude slice -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
open Drift

theorem uniform_square {P : ℝ → Prop} (h : ∀ᶠ z in 𝓝 (0:ℝ), P z) :
    ∃ δ : ℝ, 0<δ ∧ ∀ a : ℝ, |a|≤δ → P (a^2) := by
  have t : Tendsto (fun a : ℝ => a^2) (𝓝 0) (𝓝 0) := by
    simpa only [zero_pow (by decide : 2≠0)] using
      (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id).pow 2
  obtain ⟨d,k,b⟩ := Metric.eventually_nhds_iff.mp (t.eventually h)
  exact ⟨d/2,by positivity,fun a ha => b (by rw [Real.dist_eq,sub_zero]; linarith)⟩

theorem norm_near {E : Type} [NormedAddCommGroup E] {H : ℝ → E}
    (d : ContinuousAt H 0) : ∀ᶠ z in 𝓝 (0:ℝ), ‖H z‖ ≤ ‖H 0‖ + 1 :=
  (d.norm.eventually (gt_mem_nhds (by linarith : ‖H 0‖ < ‖H 0‖+1))).mono
    fun _ k => le_of_lt k

namespace Graph

structure Estimates (a C : ℝ) (H : Waves) : Prop where
  solved : H = source (a^2) H
  size : ‖path (a^2) H‖ ≤ C
  forcing : ‖H-source 0 0‖ ≤ C/2 * |a|^2

theorem uniform :
    ∃ (H : ℝ → Waves) (δ C : ℝ), 0<δ ∧ 0<C ∧ H 0 = source 0 0 ∧
      ∀ a : ℝ, |a|≤δ → ContDiffAt ℝ ω H (a^2) ∧ Estimates a C (H (a^2)) := by
  obtain ⟨H,h,d,e⟩ := branch
  obtain ⟨K,hK,hb⟩ := analytic_error d
  have cp := Law.beam.profile_smooth (by decide) d
  let C := 2*K + ‖path 0 (H 0)‖ + 1
  have hp : 0<C := by unfold C; positivity
  have b : ∀ᶠ z in 𝓝 (0:ℝ), ContDiffAt ℝ ω H z ∧ H z = source z (H z) ∧
      ‖path z (H z)‖ ≤ C ∧ ‖H z-source 0 0‖ ≤ C/2 * |z| := by
    filter_upwards [d.eventually (by simp),e,
      norm_near (H:=fun y => path y (H y)) cp.continuousAt,hb] with z ha he hg hf
    refine ⟨ha,he,hg.trans ?_,?_⟩
    · unfold C
      linarith
    rw [h] at hf
    exact hf.trans (mul_le_mul_of_nonneg_right
      (by unfold C; linarith [norm_nonneg (path 0 (H 0))]) (abs_nonneg _))
  obtain ⟨δ,hδ,c⟩ := uniform_square b
  refine ⟨H,δ,C,hδ,hp,h,fun a ha => ?_⟩
  obtain ⟨r,s,k,p⟩ := c a ha
  rw [abs_pow] at p
  exact ⟨r,s,k,p⟩

namespace Estimates
variable {H : Waves} {C : ℝ}

theorem limit_error (h : Estimates a C H) :
    |a^3*shift H + a^3/12| ≤ C * |a|^5 := by
  have e : a^3*shift H + a^3/12 = a^3 * (shift H - shift (source 0 0)) := by
    rw [cubic_shift]
    ring
  rw [e,abs_mul,abs_pow]
  calc
    _ ≤ |a|^3 * (2*(C/2 * |a|^2)) := mul_le_mul_of_nonneg_left
      ((shift_error ..).trans (mul_le_mul_of_nonneg_left h.forcing zero_le_two)) (by positivity)
    _ = _ := by ring

theorem derivative_error (h : Estimates a C H) (ht : 0<t) :
    |deriv (average a H) t + 3/2*a^3*Real.exp (-18*t)| ≤
      C/2 * |a|^5 * Real.exp (-t/2) := by
  apply (average_error a H ht).trans
  rw [fall_eq ht.le]
  apply le_trans (b:=|a|^3 * (Real.exp (-t/2) * (C/2 * |a|^2)))
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h.forcing (Real.exp_pos _).le) (by positivity)
  exact le_of_eq (by ring)

theorem pointwise (h : Estimates a C H) (x : ℝ) (ht : 0≤t) :
    |height a H t x + a^3/12| ≤ C * |a|^5 + C * |a| * Real.exp (-t/2) := by
  apply (height_error a H t x).trans
  rw [fall_eq ht]
  apply le_trans (b:=|a| * (Real.exp (-t/2) * C) + |a|^3 * (2*(C/2 * |a|^2)))
  · exact add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h.size (Real.exp_pos _).le) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.forcing zero_le_two)
        (by positivity))
  exact le_of_eq (by ring)

theorem floor {l b : ℝ} (h : Estimates (l*b) C H) (hl : 0≤l)
    (hb : b ∈ Icc (0:ℝ) 1) (x : ℝ) (ht : 0≤t) :
    -(l*b)^3 / 12 - C*l^5 - C*l*Real.exp (-t/2) ≤ height (l*b) H t x := by
  have hC := (norm_nonneg _).trans h.size
  have d : |l*b| ≤ l := by
    rw [abs_of_nonneg (mul_nonneg hl hb.1)]
    exact mul_le_of_le_one_right hl hb.2
  have e : C * |l*b|^5 + C * |l*b| * Real.exp (-t/2) ≤
      C*l^5 + C*l*Real.exp (-t/2) := by gcongr
  linarith only [(abs_le.mp ((h.pointwise x ht).trans e)).1]

end Estimates
end Graph

end

/-! ## The periodic graph theorem with a common amplitude interval -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}
open Drift
namespace Graph

/-- The same branch and constants work for the whole closed amplitude interval. -/
theorem periodic_family :
    ∃ (H : ℝ → Waves) (δ C : ℝ), 0<δ ∧ 0<C ∧
      ∀ l : ℝ, 0≤l → l≤δ → ∀ b ∈ Icc (0:ℝ) 1,
        let a := l*b
        let u := H (a^2)
        ContDiffAt ℝ ω H (a^2) ∧ Motion a (height a u) ∧ Estimates a C u ∧
        Tendsto (average a u) atTop (𝓝 (a^3*shift u)) ∧
        |a^3*shift u + a^3/12| ≤ C * |a|^5 ∧
        (∀ t : ℝ, 0<t → |deriv (average a u) t + 3/2*a^3*Real.exp (-18*t)| ≤
          C/2 * |a|^5 * Real.exp (-t/2)) ∧
        ∀ t : ℝ, 0≤t → ∀ x, -a^3/12 - C*l^5 - C*l*Real.exp (-t/2) ≤ height a u t x := by
  obtain ⟨H,δ,C,k,p,_,q⟩ := uniform
  refine ⟨H,δ,C,k,p,fun l hl ml b hb => ?_⟩
  have d : |l*b| ≤ δ := by
    rw [abs_of_nonneg (mul_nonneg hl hb.1)]
    exact (mul_le_of_le_one_right hl hb.2).trans ml
  obtain ⟨r,e⟩ := q _ d
  exact ⟨r,motion e.solved,e,average_limit ..,e.limit_error,fun _ ht => e.derivative_error ht,
    fun _ ht x => e.floor hl hb x ht⟩

end Graph

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Graph.average_deriv
#print axioms MigrationGeometry.Carrier.WaveFlow.Graph.average_limit
#print axioms MigrationGeometry.Carrier.WaveFlow.Graph.average_error
#print axioms MigrationGeometry.Carrier.WaveFlow.Graph.height_error
#print axioms MigrationGeometry.Carrier.WaveFlow.Graph.uniform
#print axioms MigrationGeometry.Carrier.WaveFlow.Graph.Estimates.limit_error
#print axioms MigrationGeometry.Carrier.WaveFlow.Graph.Estimates.derivative_error
#print axioms MigrationGeometry.Carrier.WaveFlow.Graph.Estimates.floor
#print axioms MigrationGeometry.Carrier.WaveFlow.Graph.periodic_family
