import Migration.Carrier.Macroscopic.CommonUnits

/-! # Joint regularity on a closed cylinder from Fourier estimates -/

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

/-- Time continuity, including the two faces, of spatial derivatives through order j. -/
structure SpatialTrace (j : ℕ) (f : Wiener.Field a b) : Prop where
  space : Damped.Classical j f
  joint : ∀ i ≤ j, Continuous (Damped.jet i f)

abbrev SmoothInSpace (a b : ℝ) (j : ℕ) (X : ℝ → ℝ → ℂ) :=
  SpatialTrace j (Release.read (a:=a) (b:=b) X)

/-- A continuous representative of the interior velocity up to both faces. -/
def HasVelocity (a b : ℝ) (X : ℝ → ℝ → ℂ) :=
  ∃ v : Wiener.Field a b, Continuous v ∧
    ∀ (t : Icc a b), (t:ℝ) ∈ Ioo a b → ∀ x,
      HasDerivAt (fun s => X s x) (v (t,x)) (t:ℝ)

theorem SpatialTrace.continuous (d : SpatialTrace j f) : Continuous f := by
  simpa only [zero_jet] using d.joint 0 (Nat.zero_le _)

theorem SpatialTrace.lower (d : SpatialTrace j f) (e : i ≤ j) :
    SpatialTrace i f :=
  ⟨fun τ => (d.space τ).of_le (by exact_mod_cast e),fun _ k => d.joint _ (k.trans e)⟩

theorem SpatialTrace.of_cap (n : 0 < N) (d : Cap N j f K) : SpatialTrace j f := by
  have u : Cap N (0+j) f K := by simpa using d
  exact ⟨cap_classical u,fun i h => (field_regular n (bounded_derivatives u h)).1⟩

theorem SpatialTrace.add (d : SpatialTrace j f) (e : SpatialTrace j g) :
    SpatialTrace j (f+g) := by
  refine ⟨fun τ => (d.space τ).add (e.space τ),?_⟩
  intro i k
  have r : Damped.jet i (f+g) = Damped.jet i f + Damped.jet i g :=
    funext fun p => iteratedDeriv_add ((d.lower k).space p.1).contDiffAt
      ((e.lower k).space p.1).contDiffAt
  rw [r]
  exact (d.joint _ k).add (e.joint _ k)

theorem SpatialTrace.through_four (n : 0 < N) (d : Damped.Classical 5 f)
    (e : ∀ i ≤ 4, Cap N 1 (Damped.jet i f) M) : SpatialTrace 5 f := by
  refine ⟨d,?_⟩
  intro i k
  by_cases v : i ≤ 4
  · exact (field_regular n (e i v)).1
  have r : i = 5 := by omega
  have z : Damped.jet i f = Damped.jet 1 (Damped.jet 4 f) := by
    subst i
    funext p
    change iteratedDeriv 5 (Terminal.slice f p.1) p.2 =
      iteratedDeriv 1 (iteratedDeriv 4 (Terminal.slice f p.1)) p.2
    rw [iteratedDeriv_succ (n:=4),iteratedDeriv_one]
  rw [z]
  exact (SpatialTrace.of_cap n (e 4 le_rfl)).joint 1 le_rfl

theorem SpatialTrace.primitive (c : Continuous f) (d : ∀ τ, Differentiable ℝ (Terminal.slice f τ))
    (e : ∀ τ, deriv (Terminal.slice f τ) = Terminal.slice g τ) (v : SpatialTrace j g) :
    SpatialTrace (j+1) f := by
  refine ⟨?_,?_⟩
  · intro τ
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    exact ⟨d τ,by simp,by rw [e]; exact v.space τ⟩
  rintro (_|i) k
  · rwa [zero_jet]
  have h : Damped.jet (i+1) f = Damped.jet i g := by
    funext p
    rw [Damped.jet,iteratedDeriv_succ',e]
    rfl
  rw [h]
  exact v.joint _ (Nat.le_of_succ_le_succ k)

end

/-! ## Spatial and temporal regularity of the moving references -/

section
open Wiener Evolution Frequency LongPeriod CellFourier Reconstruction Damped Terminal
open Modulation Release Orbit Macroscopic
variable {a b A B S C E F G J K L M r t x κ : ℝ} {N : ℤ} {j i : ℕ}
  {X Y Z H : ℝ → ℝ → ℂ} {γ : ℝ → ℂ} {f g : Wiener.Field a b}

def SmoothSlab (a b : ℝ) (X : ℝ → ℝ → ℂ) :=
  ∀ t ∈ Icc a b, ∀ x, ContDiffAt ℝ ∞ (Function.uncurry X) (t,x)

theorem SmoothSlab.joint (h : SmoothSlab a b X) :
    Continuous (Release.read (a:=a) (b:=b) X) := by
  have d : Continuous (fun p : Cylinder a b => ((p.1:ℝ),p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  rw [continuous_iff_continuousAt]
  exact fun q => (h _ q.1.property q.2).continuousAt.comp (f:=fun p : Cylinder a b => ((p.1:ℝ),p.2)) d.continuousAt

theorem SmoothSlab.trace (h : SmoothSlab a b X) (j : ℕ) :
    SmoothInSpace a b j X := by
  induction j generalizing X with
  | zero =>
    refine ⟨fun τ => Fourth.finite (smooth_slice (h _ τ.property)) 0,?_⟩
    intro i k
    rw [Nat.eq_zero_of_le_zero k,zero_jet]
    exact h.joint
  | succ j ih =>
    have k : SmoothSlab a b (da X) := fun t e x => da_smooth (h t e x)
    exact SpatialTrace.primitive h.joint
      (fun τ => (smooth_slice (h _ τ.property)).differentiable (by decide))
      (fun _ => rfl) (ih k)

theorem SmoothSlab.velocity (h : SmoothSlab a b X) : HasVelocity a b X :=
  ⟨_,SmoothSlab.joint (X:=dt X) (fun t e x => dt_smooth (h t e x)),
    fun τ _ x => time_slice (h _ τ.property x)⟩

theorem track_smooth (n : ℤ) (h : RegularOn Y (Icc A B))
    (s : ∀ t ∈ Icc a b, TwoModes.rate n*t ∈ Icc A B) :
    SmoothSlab a b (track Y (n:ℝ)⁻¹) := by
  intro t e x
  have v := h.smooth _ (s _ e) ((n:ℝ)⁻¹*x)
  have d : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (TwoModes.rate n*p.1,(n:ℝ)⁻¹*p.2)) (t,x) :=
    (contDiffAt_const.mul contDiffAt_fst).prodMk (contDiffAt_const.mul contDiffAt_snd)
  have f := (contDiffAt_const (c:=((drift:ℂ) / ((n:ℝ)⁻¹:ℝ)))).mul (v.comp (t,x) d)
  exact (f.add ((P_smooth.contDiffAt.comp _ contDiffAt_snd).mul
    ((da_smooth v).comp (t,x) d))).sub (((contDiffAt_const (c:=(((n:ℝ)⁻¹:ℝ):ℂ))).mul
      (Q_smooth.contDiffAt.comp _ contDiffAt_snd)).mul ((da_smooth (da_smooth v)).comp (t,x) d))

open Comparison
theorem reference_smooth (h : Phase γ) (w : Forward Z) (N : ℤ) (S : ℝ) :
    SmoothSlab 0 S (Comparison.reference γ Z N) := by
  intro t e x
  have d : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (N:ℝ)⁻¹*p.2) (t,x) :=
    contDiffAt_const.mul contDiffAt_snd
  have k : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => observe N p.1 p.2) (t,x) :=
    contDiffAt_fst.prodMk (d.prodMk contDiffAt_snd)
  exact (contDiffAt_const.mul (h.regular.contDiffAt.comp (t,x) d)).add
    (((ripple_smooth h w).regular _ e.1).comp _ k)

end

end Junction

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Junction.SpatialTrace.primitive
#print axioms MigrationGeometry.Carrier.Junction.SpatialTrace.through_four
#print axioms MigrationGeometry.Carrier.Junction.track_smooth
#print axioms MigrationGeometry.Carrier.Junction.reference_smooth
