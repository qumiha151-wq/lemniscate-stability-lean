import LengthGrowth.ActualFlow.ModeBand

/-! Summable majorants for the solution at two more spatial orders
than the forcing. The same majorants control the time-integrated
energy at four more orders. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {u v : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {T R ω : ℝ} {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ}
variable {l : ℝ → ℝ}

def modeCost (ξ : ℕ → ℝ) (W : ℝ → Fin 5 → ℝ → ℝ) (n i : ℕ) (t : ℝ) :=
  (1+(ξ i)^2)^n * (modeValue W (ξ i) t)^2

theorem UnitFlow.cost_cont (h : UnitFlow R ω l W Q) (ξ : ℕ → ℝ) (n i : ℕ) :
    Continuous (modeCost ξ W n i) :=
  continuous_const.mul ((modePair_cont (f := fun t => W t 0) h.weak.c₀
    (modeSin_cont (ξ i))).pow 2)

theorem modeCost_nonneg (ξ : ℕ → ℝ) (W : ℝ → Fin 5 → ℝ → ℝ) (n i : ℕ) (t : ℝ) :
    0 ≤ modeCost ξ W n i t := by unfold modeCost; positivity

theorem UnitFlow.mode_cost (h : UnitFlow R ω l W Q)
    (ξ : ℕ → ℝ) (hx : ∀ i, 1 ≤ ξ i) (hc : ∀ i, Real.cos (ξ i) = 0)
    {s : ℝ} (hs : 0 < s) (ht : s ≤ T) (n : ℕ)
    (hv : Summable (fun i => modeCost ξ W (n+2) i s))
    (hf : Summable (fun i =>
      (1+(ξ i)^2)^n * ∫ t in s..T, (modeForce l W (ξ i) t)^2)) :
    ∃ B : ℕ → ℝ, Summable B ∧
      (∀ i, ∀ t ∈ Icc s T, |modeCost ξ W (n+2) i t| ≤ B i) ∧
      Summable (fun i => ∫ t in s..T, modeCost ξ W (n+4) i t) := by
  obtain ⟨α,hα,ha⟩ := h.mode_coercive (hs.trans_le ht)
  let B := fun i => modeCost ξ W (n+2) i s + 4/α *
    ((1+(ξ i)^2)^n * ∫ t in s..T, (modeForce l W (ξ i) t)^2)
  have hb : Summable B := hv.add (hf.mul_left (4/α))
  have step (i : ℕ) (t : ℝ) (ht' : t ∈ Icc s T) :
      modeCost ξ W (n+2) i t + α/4*(∫ r in s..t, modeCost ξ W (n+4) i r) ≤ B i := by
    have he := h.mode_band hα ha hs ht {i} ξ (fun j _ => hx j) (fun j _ => hc j) n t ht'
    simp only [bandEnergy,Finset.sum_singleton] at he
    unfold B
    conv_rhs => rhs; rhs; rw [← intervalIntegral.integral_const_mul]
    exact he
  have hn (i : ℕ) (t : ℝ) (ht' : s ≤ t) :
      0 ≤ ∫ r in s..t, modeCost ξ W (n+4) i r :=
    intervalIntegral.integral_nonneg ht' (fun r _ => modeCost_nonneg ξ W _ _ r)
  refine ⟨B,hb,?_,?_⟩
  · intro i t ht'
    rw [abs_of_nonneg (modeCost_nonneg _ _ _ _ _)]
    exact (le_add_of_nonneg_right (mul_nonneg (by positivity) (hn i t ht'.1))).trans
      (step i t ht')
  refine Summable.of_nonneg_of_le (fun i => hn i T ht) ?_ (hb.mul_left (α/4)⁻¹)
  intro i
  apply (le_inv_mul_iff₀ (by positivity : 0 < α/4)).mpr
  exact (le_add_of_nonneg_left (modeCost_nonneg ξ W _ i T)).trans (step i T ⟨ht,le_rfl⟩)

theorem mode_good_time {p : ℝ → Prop} {a : ℝ} (ha : 0 < a) (h : ∀ᵐ t ∂half, p t) :
    ∃ s, 0 < s ∧ s ≤ a ∧ p s := by
  have hm : endMeasure a ≤ half :=
    Measure.restrict_mono (show Ioc 0 a ⊆ Ioi 0 from fun _ h => h.1) le_rfl
  have : NeZero (endMeasure a) := ⟨by
    intro e
    have he : endMeasure a univ = 0 := by rw [e]; simp
    simp [endMeasure,Real.volume_Ioc,ha.not_ge] at he⟩
  obtain ⟨s,hs,hp⟩ := ((ae_restrict_mem measurableSet_Ioc).and (ae_mono hm h)).exists
  exact ⟨s,hs.1,hs.2,hp⟩

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.UnitFlow.mode_cost
#print axioms LengthGrowth.RotatingFront.Rows.Join.mode_good_time
