import Migration.Carrier.Smoothing.JointGain

/-! # Positive time joint smoothness of the arclength equation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Smoothing

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

open ArcGauge
variable {i j : ℕ}


open Departure
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : ℝ → ℝ → E} {u : ℝ → ℝ → F} {z : Parameters}

variable {p q : ℝ → ℝ → ℝ}

theorem Rows.smul (v : Rows a b j p) (w : Rows a b j f) :
    Rows a b j (fun t x => p t x • f t x) :=
  (v.pair w).map (fun y => y.1 • y.2) fun _ _ _ => contDiffAt_fst.smul contDiffAt_snd

theorem Rows.mul (v : Rows a b j p) (w : Rows a b j q) :
    Rows a b j (fun t x => p t x * q t x) := v.smul w

theorem Rows.mul_const (v : Rows a b j p) (c : ℝ) :
    Rows a b j (fun t x => p t x * c) := v.mul (.const c)

theorem Rows.inv (v : Rows a b j p) (w : ∀ t ∈ Ioo a b, ∀ x, p t x ≠ 0) :
    Rows a b j (fun t x => (p t x)⁻¹) :=
  v.map (fun y => y⁻¹) fun _ h x => contDiffAt_id.inv (w _ h x)

theorem Rows.div_const (v : Rows a b j p) (r : ℝ) :
    Rows a b j (fun t x => p t x / r) := by
  simp only [div_eq_mul_inv]
  exact v.mul_const _

theorem Rows.pow (v : Rows a b j p) (n : ℕ) :
    Rows a b j (fun t x => p t x ^ n) :=
  v.map (fun y => y ^ n) fun _ _ _ => contDiffAt_id.pow n

theorem Rows.dot (v : Rows a b j X) (w : Rows a b j V) :
    Rows a b j (fun t x => inner ℝ (X t x) (V t x)) :=
  (v.pair w).map (fun y => inner ℝ y.1 y.2) fun _ _ _ => contDiffAt_fst.inner ℝ contDiffAt_snd

variable (d : Immersion a b X) (h : Rows a b j X)
include d h

theorem speed_rows : Rows a b j (fun t => Flow.speed (X t)) :=
  h.partial.map norm fun _ p x => contDiffAt_id.norm ℝ (d.speed _ (Ioo_subset_Icc_self p) x)

theorem arc_rows (v : Rows a b j f) :
    Rows a b j (fun t => Flow.arcDerivative (X t) (f t)) :=
  ((speed_rows d h).inv fun _ p x =>
    norm_ne_zero_iff.mpr (d.speed _ (Ioo_subset_Icc_self p) x)).smul v.partial

theorem tangent_rows : Rows a b j (fun t => Flow.tangent (X t)) := arc_rows d h h

theorem normal_rows : Rows a b j (fun t => Flow.normal (X t)) :=
  (tangent_rows d h).map (fun z => Complex.I*z) fun _ _ _ =>
    contDiffAt_const.mul contDiffAt_id

theorem bend_rows : Rows a b j (fun t => Flow.curvature (X t)) :=
  ((normal_rows d h).dot (arc_rows d h (tangent_rows d h))).congr
    fun _ _ _ => curvature_inner _ _

theorem normal_speed_rows (κ : ℝ) : Rows a b j (fun t => normalSpeed κ (X t)) := by
  have v := bend_rows d h
  have m := arc_rows d h (arc_rows d h v)
  exact ((Rows.const κ).mul v).sub (m.add ((v.pow 3).div_const 2))

end

/-! ## All mixed derivatives across both former junctions -/

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

open ArcGauge
variable {i j : ℕ}

theorem work_rows (d : Immersion a b X) (h : Rows a b j X) (κ : ℝ) :
    Rows a b j (fun t => workTo κ (X t)) :=
  (((bend_rows d h).mul (normal_speed_rows d h κ)).mul (speed_rows d h)).integral

theorem flux_rows (d : Immersion a b X) (h : Rows a b j X) (κ : ℝ) :
    Rows a b j (fun t => tangentFlux κ (X t)) := by
  have v := work_rows d h κ
  have p : Rows a b j (fun t _ => dilationRate κ (X t)) :=
    ((v.at_point (2*π)).map Neg.neg (fun _ _ _ => contDiffAt_id.neg)).div_const (2*π)
  have u := (speed_rows d h).integral
  have k : Rows a b j (fun t _ => ArcGauge.stretch (X t)) :=
    (u.at_point (2*π)).div_const (2*π)
  have w : Rows a b j (fun t => coordinate (X t)) := by
    change Rows a b j (fun t x => lengthTo (X t) x / ArcGauge.stretch (X t))
    simp only [div_eq_mul_inv]
    exact u.mul (k.inv fun _ e _ => (stretch_pos d (Ioo_subset_Icc_self e)).ne')
  exact v.add (w.mul p)

theorem equal_coordinate (d : EqualFlow a b κ X) (h : t ∈ Icc a b) :
    coordinate (X t) = id := by
  funext x
  simp only [coordinate,lengthTo,d.scale _ h,intervalIntegral.integral_const,
    smul_eq_mul,sub_zero,mul_div_cancel_right₀ _ (stretch_pos d.toImmersion h).ne',id_eq]

theorem equal_label (d : EqualFlow a b κ X) (h : t ∈ Icc a b) :
    label (X t) = id := by
  rw [label,equal_coordinate d h]
  exact funext fun x => Function.leftInverse_invFun Function.injective_id x

theorem mean_rows (d : EqualFlow a b κ X) (h : Rows a b j X) :
    Rows a b j (fun t _ => fluxMean κ (X t)) := by
  apply (((flux_rows d.toImmersion h κ).integral.at_point (2*π)).div_const (2*π)).congr
  intro t e x
  rw [fluxMean,equal_label d (Ioo_subset_Icc_self e)]
  rfl

theorem velocity_rows (d : EqualFlow a b κ X) (h : Rows a b j X) :
    Rows a b j (fun t => balancedVelocity κ (X t)) :=
  ((normal_speed_rows d.toImmersion h κ).smul (normal_rows d.toImmersion h)).add
    (((flux_rows d.toImmersion h κ).sub (mean_rows d h)).smul (tangent_rows d.toImmersion h))

theorem joint_rows (d : EqualFlow a b κ X) (j : ℕ) : Rows a b j X := by
  induction j with
  | zero => exact flow_rows d
  | succ j ih => exact ih.gain (velocity_rows d ih) fun _ h => d.full h

/-- A single smooth vector evolution on the open time interval. In particular
both former seams are ordinary interior points. -/
theorem smooth_inside (d : EqualFlow a b κ X) (h : t ∈ Ioo a b) (x : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry X) (t,x) :=
  Rows.finish (joint_rows d) h x

theorem smooth_on (d : EqualFlow a b κ X) :
    ContDiffOn ℝ ∞ (Function.uncurry X) (Ioo a b ×ˢ univ) :=
  fun z e => (smooth_inside d e.1 z.2).contDiffWithinAt

theorem interior_slab (d : EqualFlow a b κ X) (p : a < s) (q : t < b) :
    SmoothSlab s t X :=
  fun _ h => smooth_inside d ⟨p.trans_le h.1,h.2.trans_lt q⟩

end

end Smoothing

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Smoothing.normal_speed_rows
#print axioms MigrationGeometry.Carrier.Smoothing.joint_rows
#print axioms MigrationGeometry.Carrier.Smoothing.smooth_inside
#print axioms MigrationGeometry.Carrier.Smoothing.interior_slab
