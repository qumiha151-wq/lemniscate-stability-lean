import SolitonClassification.Spiral.UnitGeometry

/-! # The two handedness choices and all the unit-generator limits -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section

variable {σ C : ℝ} {f : ℕ → Profile}

structure UnitLimits (C σ : ℝ) (f : ℕ → Profile) : Prop where
  amplitude : Tendsto (fun i => (f i).A) atTop atTop
  angle : Tendsto (fun i => crossingAngle (f i)) atTop (𝓝 (π/2))
  length : Tendsto (fun i => (f i).c.period/(f i).A) atTop (𝓝 Ray.diameterLength)
  density : Tendsto (fun i => ((roots (f i)).ncard:ℝ)/(f i).A^2) atTop (𝓝 kappaStar)
  dilation : Tendsto (fun i => (f i).a) atTop (𝓝 1)
  vanishes : Tendsto (fun i => (f i).b) atTop (𝓝 0)
  sharp : Tendsto (fun i => (f i).b/(f i).a*(f i).A^((2:ℝ)/3))
      atTop (𝓝 (σ*pitchConstant C))
  positive : 0 < pitchConstant C

abbrev units (f : ℕ → Profile) (e : σ^2=1) (i : ℕ) := unitProfile (f i) e

namespace LimitsAtInfinity
variable (l : LimitsAtInfinity C f) (a : ∀ i, (f i).a=1) (e : σ^2=1)
include l a

theorem factors :
    Tendsto (fun i => (unitScale (f i) e).t) atTop (𝓝 1) := by
  have h : Tendsto (fun i => rateSize (f i)) atTop (𝓝 1) := by
    simp only [rateSize,a,one_pow]
    simpa only [zero_pow (by decide : 2 ≠ 0),add_zero] using
      (l.vanishes.pow 2).const_add 1
  have t := h.sqrt.sqrt.sqrt
  rw [Real.sqrt_one,Real.sqrt_one,Real.sqrt_one] at t
  simpa only [inv_one,unitScale] using t.inv₀ one_ne_zero

theorem spin :
    Tendsto (fun i => (units f e i).b/(units f e i).a*(units f e i).A^((2:ℝ)/3))
      atTop (𝓝 (σ*pitchConstant C)) := by
  have m := (l.factors a e).rpow_const (p:=(2:ℝ)/3) (Or.inl one_ne_zero)
  have h := ((l.sharp.mul m).const_mul σ)
  rw [Real.one_rpow,mul_one] at h
  apply h.congr
  intro i
  let d := unitScale (f i) e
  unfold units unitProfile
  rw [d.amplitude,d.pitch,Real.mul_rpow d.pos.le (f i).Ap.le]
  change _ = σ*_ * _
  ring

theorem normalized (g : Tendsto (fun i => ((roots (f i)).ncard:ℝ)/(f i).H)
    atTop (𝓝 kappaStar)) : UnitLimits C σ (units f e) := by
  have y := l.factors a e
  have m := y.pow 2
  have z := y.pow 4
  rw [one_pow] at m z
  refine ⟨?_,?_,?_,?_,?_,?_,l.spin a e,l.positive⟩
  · apply (l.amplitude.atTop_mul_pos zero_lt_one y).congr
    intro i
    exact (mul_comm _ _).trans ((unitScale (f i) e).amplitude _ _).symm
  · apply l.angle.congr
    intro i
    exact congrArg Real.arccos ((unitScale (f i) e).cos (f i) (valid _ e)).symm
  · have h := l.length.div m one_ne_zero
    rw [div_one] at h
    exact h.congr (fun i => ((unitScale (f i) e).length _ _).symm)
  · have h := g.div m one_ne_zero
    rw [div_one] at h
    apply h.congr
    intro i
    rw [Profile.A_sq,units,unitProfile,Scale.peak,Scale.roots_bij _ _ _ |>.ncard_eq]
    simp only [Pi.div_apply]
    ring
  · apply z.congr
    intro i
    change _ = (unitScale (f i) e).t^4*(f i).a
    rw [a,mul_one]
  · have h := (z.const_mul σ).mul l.vanishes
    rw [mul_zero] at h
    exact h

end LimitsAtInfinity

end

/-! ## Every large even count and both rotations in unit-generator normalization -/

section

variable {σ C : ℝ} {f : ℕ → Profile}

theorem opposite (p : Profile) (s : ℝ) :
    (unitProfile p (σ:=-1) (by norm_num)).X s =
      conj ((unitProfile p (σ:=1) (by norm_num)).X s) := by
  unfold unitProfile
  rw [Scale.position,Scale.position]
  simp [Scale.act,unitScale]

/-- The single index set works simultaneously for the two opposite rotations.
The homothety is fixed by unit generator norm, so the images are conjugate. -/
theorem canonical_counts :
    ∃ (C : ℝ) (N : ℕ) (g : ℕ → Profile), C ≤ -1/100 ∧
      ∀ σ : ℝ, ∀ e : σ^2=1,
        (∀ i, Canonical (units g e i) σ ∧ Count (units g e i) (2*(i+N+1))) ∧
        UnitLimits C σ (units g e) := by
  obtain ⟨C,N,g,j,h,l,k⟩ := all_counts
  exact ⟨C,N,g,j,fun _ e =>
    ⟨fun i => ⟨(h i).1.canonical e,(h i).2.canonical e⟩,
     l.normalized (fun i => (h i).1.dilation) e k⟩⟩

theorem canonical_even :
    ∀ᶠ n : ℕ in atTop, Even n →
      ∃ p q : Profile, Canonical p 1 ∧ Canonical q (-1) ∧ Count p n ∧ Count q n ∧
        ∀ s, q.X s=conj (p.X s) := by
  filter_upwards [every_large_even] with n h e
  obtain ⟨p,g,c⟩ := h e
  have i : (1:ℝ)^2=1 := by norm_num
  have j : (-1:ℝ)^2=1 := by norm_num
  exact ⟨_,_,g.canonical i,g.canonical j,c.canonical i,c.canonical j,opposite p⟩

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.LimitsAtInfinity.factors
#print axioms ClosedSimilarity.Limits.Spiral.LimitsAtInfinity.normalized
#print axioms ClosedSimilarity.Limits.Spiral.opposite
#print axioms ClosedSimilarity.Limits.Spiral.canonical_counts
#print axioms ClosedSimilarity.Limits.Spiral.canonical_even
