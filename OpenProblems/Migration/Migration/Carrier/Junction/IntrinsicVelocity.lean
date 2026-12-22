import Migration.Carrier.Junction.AssembledFamily

/-! # The physical normal derivative at every time face -/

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

open Comparison
variable {u v : ℂ} {τ : Icc a b}

theorem Immersion.space (d : Immersion a b X) (h : t ∈ Icc a b) :
    ContDiff ℝ 5 (X t) := d.spatial.space ⟨_,h⟩

theorem Immersion.tan (d : Immersion a b X) :
    Continuous (fun p : Cylinder a b => Flow.tangent (X p.1) p.2) := by
  have h := (SpatialTrace.derivatives d.spatial).1
  have i : ∀ p : Cylinder a b, (‖deriv (X p.1) p.2‖:ℂ) ≠ 0 :=
    fun y => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (d.speed _ y.1.property _))
  simp only [tangent_ratio,Flow.speed]
  exact h.div (Complex.continuous_ofReal.comp h.norm) i

theorem Immersion.normal (d : Immersion a b X) :
    Continuous (fun p : Cylinder a b => Flow.normal (X p.1) p.2) :=
  continuous_const.mul d.tan

theorem Immersion.bend (d : Immersion a b X) :
    Continuous (fun p : Cylinder a b => Flow.curvature (X p.1) p.2) := by
  obtain ⟨h,k,_⟩ := SpatialTrace.derivatives d.spatial
  have n : ∀ p : Cylinder a b, deriv (X p.1) p.2 ≠ 0 := fun p => d.speed _ p.1.property _
  have e (y : Cylinder a b) : Flow.curvature (X y.1) y.2 =
      (da (da X) y.1 y.2 / da X y.1 y.2).im / ‖da X y.1 y.2‖ :=
    Modulation.curvature ((Fourth.lower (d.space y.1.property) : ContDiff ℝ 4 (deriv (X y.1))).differentiable
      (by decide) _) (n y)
  simp_rw [e]
  exact (Complex.continuous_im.comp (k.div h n)).div h.norm
    (fun p => norm_ne_zero_iff.mpr (n p))

theorem static_force (e : ContDiff ℝ 4 γ) (d : deriv γ x ≠ 0) :
    Flow.force γ x = ‖deriv γ x‖ * (Comparison.rate
      (deriv γ x,deriv (deriv γ) x,deriv (deriv (deriv γ)) x,
        deriv (deriv (deriv (deriv γ))) x,0)).im := by
  simpa only [Comparison.raw,normalDefect,Modulation.defect,dt,deriv_const,
    inner_zero_right,zero_add] using
    (physical_rate (X:=fun _ => γ) (t:=0) e d).symm

theorem Immersion.bendingForce (d : Immersion a b X) :
    Continuous (fun p : Cylinder a b => Flow.force (X p.1) p.2) := by
  obtain ⟨c,f,g,h⟩ := SpatialTrace.derivatives d.spatial
  let r (p : Cylinder a b) : Fields := (da X p.1 p.2,da (da X) p.1 p.2,
    da (da (da X)) p.1 p.2,da (da (da (da X))) p.1 p.2,0)
  have q : Continuous r := c.prodMk (f.prodMk (g.prodMk (h.prodMk continuous_const)))
  have m : Continuous (Comparison.rate ∘ r) :=
    continuous_iff_continuousAt.mpr fun p =>
      (rate_smooth (p:=r p) (d.speed _ p.1.property _)).continuousAt.comp q.continuousAt
  have v : (fun p : Cylinder a b => Flow.force (X p.1) p.2) =
      fun p => ‖(r p).1‖ * (Comparison.rate (r p)).im :=
    funext fun p => static_force ((d.space p.1.property).of_le (by decide))
      (d.speed _ p.1.property _)
  rw [v]
  exact q.fst.norm.mul (Complex.continuous_im.comp m)

end

/-! ## The continuous velocity represents the one-sided derivative at both ends -/

section
open Wiener Evolution Frequency LongPeriod CellFourier Reconstruction Damped Terminal
open Modulation Release Orbit Macroscopic
variable {a b A B S C E F G J K L M r t x κ : ℝ} {N : ℤ} {j i : ℕ}
  {X Y Z H : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {f g : Wiener.Field a b}

open Comparison
variable {u v : ℂ} {τ : Icc a b}

theorem derivative_faces {f g : ℝ → ℂ} (c : ContinuousOn f (Icc a b))
    (m : Continuous g) (u : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t)
    (h : t ∈ Icc a b) : HasDerivWithinAt f (g t) (Icc a b) t := by
  have e (s) (w : s ∈ Icc a b) : f s = (∫ y in a..s, g y) + f a := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le w.1
      (c.mono (Icc_subset_Icc le_rfl w.2)) (fun t h => u t (Ioo_subset_Ioo le_rfl w.2 h))
      (m.intervalIntegrable _ _),sub_add_cancel]
  have v := intervalIntegral.integral_hasDerivAt_right (m.intervalIntegrable a t)
      (m.stronglyMeasurableAtFilter _ _) m.continuousAt
  exact (v.add_const _).hasDerivWithinAt.congr e (e t h)

theorem Immersion.time_continuous (d : Immersion a b X) (x : ℝ) :
    ContinuousOn (fun t => X t x) (Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact d.spatial.continuous.comp (continuous_id.prodMk continuous_const)

def normalSpeed (κ : ℝ) (γ : ℝ → ℂ) (x : ℝ) :=
  κ * Flow.curvature γ x - Flow.force γ x

theorem Immersion.normalSpeed_cont (d : Immersion a b X) (κ : ℝ) :
    Continuous (fun p : Cylinder a b => normalSpeed κ (X p.1) p.2) :=
  (continuous_const.mul d.bend).sub d.bendingForce

/-- An actual one-sided time derivative at every boundary point. -/
structure FaceVelocity (a b κ : ℝ) (X V : ℝ → ℝ → ℂ) : Prop where
  cont : Continuous (Function.uncurry V)
  time : ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => X s x) (V t x) (Icc a b) t
  normal : ∀ t ∈ Icc a b, ∀ x,
    inner ℝ (Flow.normal (X t) x) (V t x) = normalSpeed κ (X t) x

theorem Segment.faces (d : Segment a b κ X) (l : a < b) :
    ∃ V, FaceVelocity a b κ X V := by
  obtain ⟨v,m,k⟩ := d.velocity
  let V (t x : ℝ) := v (projIcc a b l.le t,x)
  have c : Continuous (Function.uncurry V) :=
    m.comp ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd)
  have j (x) : Continuous (fun t => V t x) := c.comp (continuous_id.prodMk continuous_const)
  have t₀ (t) (h : t ∈ Ioo a b) (x) :
      HasDerivAt (fun s => X s x) (V t x) t := by
    unfold V
    rw [projIcc_of_mem l.le (Ioo_subset_Icc_self h)]
    exact k _ h x
  refine ⟨V,c,fun _ h x => derivative_faces (d.immersion.time_continuous x) (j x)
    (fun _ i => t₀ _ i x) h,?_⟩
  intro t h x
  let q (s : ℝ) := (projIcc a b l.le s,x)
  have w : Continuous q := continuous_projIcc.prodMk continuous_const
  have e : EqOn
      (fun s => inner ℝ (Flow.normal (X (q s).1) x) (V s x))
      (fun s => normalSpeed κ (X (q s).1) x) (Ioo a b) := by
    intro s y
    have z := d.law s y x
    rw [normalDefect,Modulation.defect,(t₀ s y x).deriv] at z
    simpa only [q,projIcc_of_mem l.le (Ioo_subset_Icc_self y),normalSpeed] using
      eq_sub_of_add_eq z
  have b₀ := e.closure ((d.immersion.normal.comp w).inner (j x))
    ((d.immersion.normalSpeed_cont κ).comp w)
  rw [closure_Ioo l.ne] at b₀
  simpa only [q,projIcc_of_mem l.le h] using b₀ h

end

end Junction

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Junction.Immersion.bendingForce
#print axioms MigrationGeometry.Carrier.Junction.Immersion.bend
#print axioms MigrationGeometry.Carrier.Junction.Segment.faces
