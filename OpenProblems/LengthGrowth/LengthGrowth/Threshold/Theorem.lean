import LengthGrowth.Threshold.Center

/-! # Equivalent criteria for the circular asymptotics and the alternative -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace LengthGrowth.Threshold

open LengthGrowth.ActualFlow
open Filter Topology
namespace Dynamics
variable (c : ForwardImmersion)

/-- All conditions and limits refer to the given forward immersion. -/
def Circular : Prop :=
  K c ≠ 0 ∧ Minimal c ∧ Signed c ∧
  Tendsto (energyScale c) atTop (𝓝 (K c^4)) ∧
  Tendsto (fun t => c.length t^4/t) atTop (𝓝 (2*K c^4)) ∧
  Tendsto (fun t => c.length t^5*c.dissipation t) atTop (𝓝 (K c^6/4)) ∧
  Tendsto (error c) atTop (𝓝 0) ∧
  (∀ ε > 0, ∀ᶠ t in atTop, Uniform c ε t) ∧
  (∀ ε > 0, ∀ᶠ t in atTop, Round c ε t) ∧
  (∀ ε > 0, ∀ᶠ t in atTop, Center.Fixed c ε t) ∧
  (∀ ε > 0, ∀ᶠ t in atTop, ∀ u, |‖c.position t u‖^4/t-2| < ε)

theorem circular (hf : c.IsNormalFEF) (h : Minimal c) : Circular c :=
  ⟨turn_ne c h,h,signed c hf h,energy_limit c hf h,limit_of_product c hf h,
    dissipation_limit c hf h,error_limit c hf h,uniform_limit c hf h,shape_limit c hf h,
    Center.fixed_limit c hf h,Center.fourth_power c hf h⟩

/-- In the threshold criterion the permitted side may depend on t.
For Signed it is fixed once and for all. -/
theorem criteria (hf : c.IsNormalFEF) :
    (Circular c ↔ Minimal c) ∧
    (Circular c ↔ InBasin c) ∧
    (Circular c ↔ Light c) ∧
    (Circular c ↔ Tendsto (energyScale c) atTop (𝓝 (K c^4))) ∧
    (Circular c ↔ ∀ᶠ t in atTop, Pinched c t) ∧
    (Circular c ↔ Signed c) := by
  have e : Circular c ↔ Minimal c := ⟨fun h => h.2.1,circular c hf⟩
  have p := e.trans (pinched_iff c hf)
  exact ⟨e,e.trans ⟨fun h => energy_basin c hf ((light_iff c hf).mp h),basin_minimal c hf⟩,
    e.trans (light_iff c hf),e.trans (energy_iff c hf),p,
    ⟨fun h => h.2.2.1,fun h => p.mpr (signed_pinched c h)⟩⟩

/-- Quantitative rigidity on the complementary branch. The measure of
the two-sided times is taken with density (2E/L)^2. -/
theorem other (hf : c.IsNormalFEF) (hn : ¬ Circular c) :
    (K c ≠ 0 → (∀ t ≥ 0, wall c < U c t) ∧
      (∀ b < wall c^2, ∃ᶠ t in atTop, b < energyScale c t)) ∧
    (∃ᶠ t in atTop, Excursions c t) ∧
    0 < share c ∧ (K c = 0 → share c = 59/8251) ∧
    Tendsto (elapsed c) atTop atTop ∧ Tendsto (spending c) atTop atTop ∧
    (∀ a < share c, ∀ᶠ t in atTop, a * elapsed c t ≤ spending c t) := by
  have h : ¬ Minimal c := fun e => hn (circular c hf e)
  refine ⟨fun hk => ⟨fun t ht => lt_of_not_ge (fun v => h (basin c hf hk ht v)),?_⟩,
    critical_excursions c hf h,positive_share c,zero_share c,divergent c hf,
    excursions_diverge c hf h,fun _ ha => density c hf h ha⟩
  intro b hb he
  exact h ((light_iff c hf).mpr ⟨hk,b,hb,he.mono (fun _ a => not_lt.mp a)⟩)

/-- No requirement on the initial turning number or any symmetry. -/
theorem dichotomy (hf : c.IsNormalFEF) :
    Circular c ∨
      (¬ Circular c ∧ ∀ a < share c, ∀ᶠ t in atTop, a*elapsed c t ≤ spending c t) := by
  by_cases h : Circular c
  · exact Or.inl h
  · exact Or.inr ⟨h,fun _ ha => density c hf (fun e => h (circular c hf e)) ha⟩

end Dynamics

end LengthGrowth.Threshold

#print axioms LengthGrowth.Threshold.Dynamics.circular
#print axioms LengthGrowth.Threshold.Dynamics.criteria
#print axioms LengthGrowth.Threshold.Dynamics.other
#print axioms LengthGrowth.Threshold.Dynamics.dichotomy
