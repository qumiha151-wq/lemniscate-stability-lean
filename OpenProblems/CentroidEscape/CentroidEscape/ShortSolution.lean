import CentroidEscape.ShortZero
import CentroidEscape.HigherRegularity

noncomputable section
open Set Real
open scoped Topology
namespace CentroidEscape.Short
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory
open scoped ContDiff Interval

def weightedProfile (w : WeightedState) : State :=
  ![w 0,w 1,4*w 2,4*w 3,16*w 4,64*w 5]

lemma weightedProfile_hasDerivAt {w : ℝ → WeightedState} {s : ℝ}
    (hw : HasDerivAt w (weightedField (w s)) s) :
    HasDerivAt (fun t=>weightedProfile (w t)) (field (weightedProfile (w s))) s := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [weightedProfile,field,weightedField] using hasDerivAt_pi.mp hw 0
  · simpa [weightedProfile,field,weightedField] using hasDerivAt_pi.mp hw 1
  · convert! (hasDerivAt_pi.mp hw 2).const_mul 4 using 1
    simp [weightedProfile,field,weightedField]
    ring
  · convert! (hasDerivAt_pi.mp hw 3).const_mul 4 using 1
    simp [weightedProfile,field,weightedField]
    ring
  · convert! (hasDerivAt_pi.mp hw 4).const_mul 16 using 1
    simp [weightedProfile,field,weightedField]
    ring
  · convert! (hasDerivAt_pi.mp hw 5).const_mul 64 using 1
    simp [weightedProfile,field,weightedField]
    ring

lemma weightedProfile_initial (p : Fin 3 → ℝ) :
    weightedProfile (shootingInitial p)=![p 0,0,0,1,p 1,0] := by
  ext i
  fin_cases i <;> simp [weightedProfile,shootingInitial]
  ring

lemma weightedProfile_shooting_fixed {a : WeightedState} (ha : shootingProjection a=0) :
    reverseState (weightedProfile a)=weightedProfile a := by
  apply shooting_fixed
  · simpa [shootingProjection,weightedProfile] using congr_fun ha 0
  · simpa [shootingProjection,weightedProfile] using congr_fun ha 1
  · simpa [shootingProjection,weightedProfile] using congr_fun ha 2

/-- Reflection and tangential reparametrization preserve the explicit
    constant in the centroid formula, including at the initial time. -/
theorem exact_rate
    {z : ℝ → State} {m : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L)
    (hz : ∀ s ∈ Icc (0:ℝ) L, HasDerivAt z (field (z s)) s)
    (h0 : reverseState (z 0) = z 0) (hfix : reverseState (z L) = z L)
    (hu : z 0 2 = 0) (hw : z 0 3 = 1)
    (hm : ∀ s ∈ Icc (0:ℝ) L, HasDerivAt m (z s 0) s)
    (hm0 : m 0 = 0) :
    ∃ γ : ℝ → ℝ → Plane,
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => γ p.1 p.2) {p | -1/4 < p.1} ∧
      (∀ t, Function.Periodic (γ t) (2*L) ∧ ContDiff ℝ ∞ (γ t)) ∧
      (∀ t, 0 ≤ t → ∀ s, 0 < ‖deriv (γ t) s‖) ∧
      (∀ t, 0 ≤ t → ∀ s, HasDerivAt (fun r => γ r s)
        ((-curveElasticForce (γ t) s) • curveUnitNormal (γ t) s) t) ∧
      ∀ t, 0 ≤ t → curveCentroidX (2*L) (γ t) = expanderRadius t * (m L / L) := by
  have hT : 0 < 2*L := by linarith
  have he : doubled z L 0 = doubled z L (2*L) := by
    rw [doubled_at_zero hL.le, doubled_at_end hL h0]
  have hf : ∀ s ∈ Icc (0:ℝ) (2*L),
      HasDerivAt (doubled z L) (field (doubled z L s)) s :=
    fun s hs => doubled_solves hz hfix hs
  let q := periodize (doubled z L) hT
  have hq : ∀ s, HasDerivAt q (field (q s)) s := periodize_solves hT he hf
  have hunit : ∀ s, tangentSquare (q s) = 1 := by
    intro s
    exact doubled_unit_tangent hL.le hz hfix hu hw
      (Ico_subset_Icc_self (toIcoMod_mem_Ico' hT s))
  have hi : (∫ s in 0..2*L, q s 0) = 2 * m L := by
    have heq : (∫ s in 0..2*L, q s 0) = ∫ s in 0..2*L, doubled z L s 0 := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hT.le]
      intro s hs
      exact congrFun (periodize_eq hT he hs) 0
    rw [heq, doubled_x_integral hL hz hfix, half_moment_integral hL.le hz hm,
      hm0, sub_zero]
  have hp := periodize_periodic (doubled z L) hT
  have hP : 2*L ≠ 0 := by positivity
  refine ⟨coherentExpandingCurve hq hp hP, ?_, ?_, ?_, ?_, ?_⟩
  · intro p ht
    exact (coherentExpandingCurve_joint_smoothAt hq hp hP ht).contDiffWithinAt
  · intro t
    exact ⟨coherentExpandingCurve_periodic hq hp hP t,
      coherentExpandingCurve_spatial_smooth hq hp hP t⟩
  · intro t ht s
    exact reparametrized_spatial_speed_pos hq hunit hp hP ht s
  · intro t ht s
    exact coherentExpandingCurve_geometric_FEF hq hunit hp hP ht s
  · intro t ht
    rw [coherentExpandingCurve_centroid hq hunit hp hP ht,expandingCurve_centroid_x hq hunit ht,hi]
    field_simp

/-- Smooth free elastic flow with an explicitly enclosed escape coefficient.
    All quantitative data enter through three chains of 24 polynomial pieces. -/
theorem smooth_FEF_centroid_escape :
    ∃ L c : ℝ, 0 < L ∧ 5048248661035/10^13 < c ∧ c < 5048248661036/10^13 ∧
    ∃ γ : ℝ → ℝ → Plane,
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => γ p.1 p.2) {p | -1/4 < p.1} ∧
      (∀ t, Function.Periodic (γ t) (2*L) ∧ ContDiff ℝ ∞ (γ t)) ∧
      (∀ t, 0 ≤ t → ∀ s, 0 < ‖deriv (γ t) s‖) ∧
      (∀ t, 0 ≤ t → ∀ s, HasDerivAt (fun r => γ r s)
        ((-curveElasticForce (γ t) s) • curveUnitNormal (γ t) s) t) ∧
      (∀ t, 0 ≤ t → curveCentroidX (2*L) (γ t) = (1 + 4*t)^(1/4:ℝ) * c) ∧
      Tendsto (fun t => curveCentroidX (2*L) (γ t)) atTop atTop := by
  obtain ⟨p,b,sol,_⟩ := matched
  obtain ⟨hL,h0,d⟩ := genuine b
  obtain ⟨lo,hi⟩ := factor b
  let z := fun s => weightedProfile (trace p s)
  have k : ∀ t ∈ Icc 0 (p 2), HasDerivAt z (field (z t)) t :=
    fun _ h => weightedProfile_hasDerivAt (d _ h)
  have h : z 0 = ![p 0,0,0,1,p 1,0] := by simp only [z,h0,weightedProfile_initial]
  have left : reverseState (z 0)=z 0 := by rw [h]; apply shooting_fixed <;> simp
  have right : reverseState (z (p 2))=z (p 2) := weightedProfile_shooting_fixed (a:=trace p (p 2)) sol
  let m := fun t => trace p t 6
  have md : ∀ s ∈ Icc 0 (p 2), HasDerivAt m (z s 0) s :=
    fun s hs => by simpa [m,z,weightedField,weightedProfile] using hasDerivAt_pi.mp (d s hs) 6
  have m0 : m 0=0 := by simp [m,h0,shootingInitial]
  obtain ⟨γ,r,g,u,e,rate⟩ := exact_rate hL k left right (by simp [h]) (by simp [h]) md m0
  refine ⟨p 2,total p/p 2,hL,lo,hi,γ,r,g,u,e,rate,?_⟩
  have pos : 0 < m (p 2)/p 2 := lt_trans (by norm_num) lo
  apply (positive_centroid_escapes pos).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact (rate t ht).symm

end CentroidEscape.Short
#print axioms CentroidEscape.Short.exact_rate
#print axioms CentroidEscape.Short.smooth_FEF_centroid_escape
