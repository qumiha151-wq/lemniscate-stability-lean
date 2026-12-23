import Migration.Carrier.MaterialPhase.MaterialEvolution
import Migration.Carrier.NormalFlow.SingleSwitch

/-! # Simple shrinking phase histories from the conserved mass and one bounded point -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MaterialPhase

section
open Correction SlowHeat
variable {Φ : Correction.Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}
open MaterialPhase.Chart Modulation
variable {U V : ℝ → ℝ → ℝ}
variable {τ : ℝ}
namespace Interior
variable (h : Interior Φ)
include h

theorem tangent_bound (b : t<0) (q : ℝ) :
    ‖tangent Φ t q‖ ≤ 1/2 + Φ.m t q := by
  have d : 1/2 ≤ Φ.D t q := by
    nlinarith [h.D_pos b.le q,h.metric_sq b.le q,(h.valid.2 _ b.le).2.2.1 q]
  rw [m_eq]
  nlinarith [mul_le_mul_of_nonneg_right d (sq_nonneg ‖tangent Φ t q‖),
    sq_nonneg (‖tangent Φ t q‖ - 1)]

theorem speed_bound (τ : ℝ) (b : t<0) (a : ℝ) :
    ‖deriv (profile Φ τ t) a‖ ≤
      size Φ τ t * (deriv (angle Φ t) a / 2 + (densityFactor Φ)⁻¹) := by
  let q := angle Φ t a
  have s := size_pos Φ τ t
  have k := h.factor_pos
  have m := h.m_pos b.le q
  rw [profile,(Material.spatial h.toSound b.le (h.angle_a b) a).deriv,Material.T,
    (h.angle_a b a).deriv,norm_mul,norm_div,norm_mul]
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos s,abs_of_pos k,
    abs_of_pos (h.m_pos b.le _)]
  calc
    _ ≤ size Φ τ t / (densityFactor Φ * Φ.m t q) * (1/2 + Φ.m t q) :=
      mul_le_mul_of_nonneg_left (h.tangent_bound b q) (by positivity)
    _ = _ := by
      change _ = size Φ τ t * ((densityFactor Φ * Φ.m t q)⁻¹ / 2 + (densityFactor Φ)⁻¹)
      field_simp

end Interior

end

/-! ## Uniform length control from the winding and the conserved period -/

section
open Correction SlowHeat
variable {Φ : Correction.Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}
open MaterialPhase.Chart Modulation
variable {U V : ℝ → ℝ → ℝ}
variable {τ : ℝ}
open Orbit NormalFlow

namespace Interior
variable (h : Interior Φ)
include h

theorem simple (r : τ<0) (b : t<0) :
    InjOn (flow Φ τ (clock Φ τ t)) (Ico 0 (2*π)) := by
  obtain ⟨_,d⟩ := (h.valid.2 _ b.le).2.2.2
  have j : Gap.Embedded (pos Φ t) :=
    (Gap.embedded_iff d.period ((smooth_slice (h.pos_smooth b)).of_le (by simp))).mpr
      ⟨d.immersed,d.simple⟩
  have k : MapsTo (angle Φ t) (Ico 0 (2*π)) (Ico (angle Φ t 0) (angle Φ t 0+2*π)) := by
    intro a ha
    refine ⟨(h.angle_mono b).monotone ha.1,?_⟩
    rw [←h.angle_shift b 0,zero_add]
    exact h.angle_mono b ha.2
  rw [h.flow_clock r b]
  intro a ha c hc e
  have z : (size Φ τ t:ℂ)≠0 := by exact_mod_cast (size_pos Φ τ t).ne'
  exact (h.angle_mono b).injective (j.simple _ (k ha) (k hc) (mul_left_cancel₀ z e))

theorem length_bound (r : τ<0) (b : t<0) :
    Repeat.length (flow Φ τ (clock Φ τ t)) ≤
      size Φ τ t * (π + 2*π/(densityFactor Φ)) := by
  have v := (h.angle_smooth.angle b).continuous_deriv (by simp)
  have w := (smooth_slice (h.profile_smooth r b)).continuous_deriv (by simp)
  have i := v.intervalIntegrable (μ:=volume) 0 (2*π)
  have u := intervalIntegral.integral_mono_on (show (0:ℝ)≤2*π by positivity)
    (w.norm.intervalIntegrable _ _)
    (((i.div_const 2).add intervalIntegrable_const).const_mul (size Φ τ t))
    (fun x _ => h.speed_bound τ b x)
  have d : (∫ a in (0:ℝ)..2*π, deriv (angle Φ t) a) = 2*π := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => ((h.angle_smooth.angle b).differentiable (by simp) x).hasDerivAt) i]
    simpa using sub_eq_iff_eq_add.mpr ((h.angle_shift b 0).trans (add_comm _ _))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (i.div_const 2)
    intervalIntegrable_const,intervalIntegral.integral_div,d,intervalIntegral.integral_const,
    smul_eq_mul] at u
  rw [h.flow_clock r b]
  exact u.trans_eq (by rw [div_eq_mul_inv (2*π)]; ring)

end Interior

end

/-! ## A regular two-sided collar around every finite phase history -/

section
open Correction SlowHeat
variable {Φ : Correction.Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}
open MaterialPhase.Chart Modulation
variable {U V : ℝ → ℝ → ℝ}
variable {τ : ℝ}
open Orbit NormalFlow

namespace Interior
variable (h : Interior Φ)
include h

theorem history (r : τ<0) (l : t<τ) : History (flow Φ τ) (clock Φ τ t) := by
  let A := clock Φ τ (t-1)
  let B := clock Φ τ (t-2)
  let C := clock Φ τ (τ/2)
  have u := l.trans r
  have v : t-1<0 := by linarith
  have w : t-2<0 := by linarith
  have j : τ/2<0 := by linarith
  have d := h.clock_mono r
  have ba : B<A := d w v (by linarith)
  have ac : A<clock Φ τ t := d v u (by linarith)
  have z : clock Φ τ t < 0 := (d u r l).trans_eq (clock_anchor Φ τ)
  have p : 0<C := (clock_anchor Φ τ).symm.trans_lt (d r j (by linarith))
  let ε := min (A-B) C
  have e : 0<ε := lt_min (sub_pos.mpr ba) p
  have s : Icc (A-ε) (0+ε) ⊆ times Φ τ :=
    (Icc_subset_Icc (show B≤A-ε from le_sub_comm.mpr (min_le_left _ _))
      (show 0+ε≤C by rw [zero_add]; exact min_le_right _ _)).trans
        ((h.times_connected r).out (clock_mem _ _ w) (clock_mem _ _ j))
  have k : Icc A 0 ⊆ times Φ τ :=
    (Icc_subset_Icc (sub_le_self _ e.le) (le_add_of_nonneg_right e.le)).trans s
  have y := h.regular r
  refine ⟨A,ε,e,⟨fun T i => y.smooth T (s i),fun T i => y.regular T (s i)⟩,
    h.cyclic r,fun T i => h.follows r T (k i),?_,ac,z⟩
  intro T i
  obtain ⟨x,b,rfl⟩ := k i
  exact h.simple r b

theorem length_vanish (r : τ<0) :
    Tendsto (fun T => Repeat.length (flow Φ τ T)) (map (clock Φ τ) atBot) (𝓝 0) := by
  have d := (h.vanish r).mul_const (π + 2*π/(densityFactor Φ))
  rw [zero_mul] at d
  rw [tendsto_map'_iff]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds d
    (Eventually.of_forall fun _ => intervalIntegral.integral_nonneg (by positivity : (0:ℝ)≤2*π)
      (fun _ _ => norm_nonneg _))
    ((eventually_lt_atBot 0).mono fun _ b => h.length_bound r b)

end Interior

end

/-! ## One bounded point suffices for contraction to the origin -/

section
open Correction SlowHeat
variable {Φ : Correction.Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}
open MaterialPhase.Chart Modulation
variable {U V : ℝ → ℝ → ℝ}
variable {τ : ℝ}
open Orbit NormalFlow

/-- Only one point of each sufficiently early profile must stay bounded. -/
def Pinned (Φ : Correction.Fields) :=
  ∃ C : ℝ, ∀ᶠ t in atBot, ∃ q, |Φ.y t q| ≤ C

theorem arc_bound {γ : ℝ → ℂ} (v : ContDiff ℝ 1 γ)
    (p : Function.Periodic γ (2*π)) (a : ℝ) :
    ‖γ 0‖ ≤ ‖γ a‖ + Repeat.length γ := by
  obtain ⟨x,w,e⟩ := p.exists_mem_Ico (by positivity) a 0
  rw [zero_add] at w
  have c := v.continuous_deriv le_rfl
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=x)
    (fun s _ => (v.differentiable (by decide) s).hasDerivAt) (c.intervalIntegrable _ _)
  have d : ‖γ x - γ 0‖ ≤ Repeat.length γ := by
    rw [←i]
    exact (intervalIntegral.norm_integral_le_integral_norm w.1).trans
      (intervalIntegral.integral_mono_interval le_rfl w.1 w.2.le
        (Eventually.of_forall fun _ => norm_nonneg _) (c.norm.intervalIntegrable _ _))
  rw [norm_sub_rev] at d
  rw [e]
  exact (norm_le_norm_add_norm_sub' (γ 0) (γ x)).trans (add_le_add_right d _)

namespace Interior
variable (h : Interior Φ)
include h

theorem pin_bound (r : τ<0) (b : t<0) (q : ℝ) :
    ‖flow Φ τ (clock Φ τ t) 0‖ ≤
      size Φ τ t * (1+|Φ.y t q|) + Repeat.length (flow Φ τ (clock Φ τ t)) := by
  have c := smooth_slice (h.flow_smooth r b)
  apply (arc_bound (c.of_le (by decide)) (h.cyclic r _) (label Φ t q)).trans
  gcongr
  rw [h.flow_clock r b,profile,Material.curve,h.angle_label b,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (size_pos _ _ _)]
  apply mul_le_mul_of_nonneg_left _ (size_pos _ _ _).le
  apply (norm_add_le _ _).trans
  simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
    using add_le_add_left (abs_cos_le_one q) |Φ.y t q|

theorem shrinking (r : τ<0) (p : Pinned Φ) : Shrinking (flow Φ τ) 0 := by
  obtain ⟨C,k⟩ := p
  refine ⟨map (clock Φ τ) atBot,inferInstance,?_,h.length_vanish r,?_⟩
  · rw [eventually_map]
    exact (eventually_lt_atBot τ).mono fun t b => h.history r b
  rw [tendsto_map'_iff,tendsto_zero_iff_norm_tendsto_zero]
  have v := ((h.vanish r).mul_const (1+C)).add (tendsto_map'_iff.mp (h.length_vanish r))
  rw [zero_mul,zero_add] at v
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds v
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [k,eventually_lt_atBot 0] with t ⟨q,w⟩ b
  exact (h.pin_bound r b q).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (add_le_add_right w _) (size_pos _ _ _).le) _)

end Interior

end

end MaterialPhase

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MaterialPhase.Interior.speed_bound
#print axioms MigrationGeometry.Carrier.MaterialPhase.Interior.simple
#print axioms MigrationGeometry.Carrier.MaterialPhase.Interior.length_bound
#print axioms MigrationGeometry.Carrier.MaterialPhase.Interior.history
#print axioms MigrationGeometry.Carrier.MaterialPhase.Interior.length_vanish
#print axioms MigrationGeometry.Carrier.MaterialPhase.Interior.shrinking
