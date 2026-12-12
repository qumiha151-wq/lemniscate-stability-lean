import SolitonClassification.FrozenCoarse
import SolitonClassification.FrozenRatios
import SolitonClassification.FrozenSandwich
import SolitonClassification.FrozenExit
import SolitonClassification.FrozenEndpoints

/-! The first half-turn without a series estimate or numerical input.
Every admissible upper comparison constant C ≥ 1 improves to its square root. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace ClosedSimilarity.FrozenStress.Incoming
variable {z : Orbit} (u : Incoming z)

private theorem sharpen {x : ℝ} (ar : u.arc x) {C : ℝ} (cp : 1 ≤ C)
    (bound : ∀ t ≤ x, z.k t^2/2 ≤ C*(1-z.g t)) :
    ∀ t ≤ x, z.k t^2/2 ≤ Real.sqrt C*(1-z.g t) := by
  have pos : 0 ≤ C := by linarith
  have one : 1 ≤ Real.sqrt C := by
    nlinarith only [cp,Real.sqrt_nonneg C,Real.sq_sqrt pos]
  have atT (t) (ht : t ≤ x) : u.arc t := fun a ha => ar a (ha.trans ht)
  have low (t) (ht : t ≤ x) : u.low t ≤ Real.sqrt C * (z.k t^2/2) := by
    apply u.low_comparison t (atT t ht) (Real.sqrt C)
    intro y hy
    apply u.lower_ratio (atT y (hy.trans ht)) one
    rw [Real.sq_sqrt pos]
    exact bound y (hy.trans ht)
  intro t ht
  apply u.high_comparison t (atT t ht) (Real.sqrt C)
  intro y hy
  exact u.greater_than_sine (atT y (hy.trans ht)) one (low y (hy.trans ht))

theorem unit_comparison {x : ℝ} (ar : u.arc x) : z.k x^2/2 ≤ 1-z.g x := by
  let B : Set ℝ := {C | 1 ≤ C ∧ ∀ t ≤ x, z.k t^2/2 ≤ C * (1-z.g t)}
  have ne : B.Nonempty := by
    refine ⟨max 1 (π^2),le_max_left _ _,?_⟩
    intro t ht
    apply (u.coarse_comparison (x:=t) (fun y hy => ar y (hy.trans ht))).trans
    exact mul_le_mul_of_nonneg_right (le_max_right _ _)
      (sub_nonneg.mpr ((u.gc t).trans_le (Real.cos_le_one _)))
  have bd : BddBelow B := ⟨1,fun _ h => h.1⟩
  have cp : 1 ≤ sInf B := le_csInf ne (fun _ h => h.1)
  have ok (t : ℝ) (ht : t ≤ x) : z.k t^2/2 ≤ sInf B * (1-z.g t) := by
    have nn : 0 ≤ 1-z.g t := sub_nonneg.mpr ((u.gc t).trans_le (Real.cos_le_one _))
    rcases nn.eq_or_lt with e|p
    · obtain ⟨C,_,hC⟩ := ne
      simpa only [← e,mul_zero] using hC t ht
    apply (div_le_iff₀ p).mp
    exact le_csInf ne (fun C hC => (div_le_iff₀ p).mpr (hC.2 t ht))
  have sq := Real.sq_sqrt (show 0 ≤ sInf B by linarith only [cp])
  have r : 1 ≤ Real.sqrt (sInf B) := by
    nlinarith only [cp,sq,Real.sqrt_nonneg (sInf B)]
  have imp : sInf B ≤ Real.sqrt (sInf B) :=
    csInf_le bd (show Real.sqrt (sInf B) ∈ B from ⟨r,u.sharpen ar cp ok⟩)
  have e : sInf B = 1 := by nlinarith only [imp,cp,sq,r]
  simpa only [e,one_mul] using ok x le_rfl

theorem lower_half {x : ℝ} (ar : u.arc x) : z.k x*cos (u.θ x/2) ≤ z.f x := by
  have b : z.k x^2/2 ≤ (1:ℝ)^2 * (1-z.g x) := by simpa using u.unit_comparison ar
  simpa only [one_mul] using u.lower_ratio ar (le_refl 1) b

theorem first_half {x : ℝ} (ar : u.arc x) : u.low x ≤ z.k x^2/2 := by
  have p := u.low_comparison x ar 1 (fun t ht => by
    rw [one_mul]
    exact u.lower_half (x:=t) (fun y hy => ar y (hy.trans ht)))
  simpa only [one_mul] using p

theorem opposite_section :
    ∃ x, u.arc x ∧ u.θ x = π ∧ 4/3 ≤ z.h x ∧ z.h x ≤ 1.64 ∧ z.B x ≤ -0.6 := by
  obtain ⟨x,ar,endp⟩ := u.opposite_exists (fun _ a => u.first_half a)
  refine ⟨x,ar,endp,u.section_bounds x ar endp ?_⟩
  intro t ht
  have it : u.arc t := fun y hy => ar y (hy.trans ht)
  exact ⟨u.lower_half it,u.upper_ratio it (u.first_half it)⟩

include u in
/-- The sign for any incoming positive orbit. Only qualitative assumptions
at negative infinity occur in the statement. -/
theorem signed_limit :
    ∃ C : ℝ, C ≤ -1/100 ∧ Tendsto z.rawI atTop (𝓝 C) ∧
      Tendsto z.h atTop atTop ∧ Tendsto z.amplitude atTop atTop ∧
      Tendsto z.along atTop (𝓝 (-1)) ∧ Tendsto z.across atTop (𝓝 0) := by
  obtain ⟨x,ar,endp,big,cap,neg⟩ := u.opposite_section
  apply z.negative_scattering x big cap neg _ _ (ar x le_rfl).2.2.le
  · rw [u.fs,endp,Real.sin_pi]
  · rw [u.gc,endp,Real.cos_pi]

end ClosedSimilarity.FrozenStress.Incoming
#print axioms ClosedSimilarity.FrozenStress.Incoming.signed_limit
