import LengthGrowth.LongChords.MarkedErrors

/-! # Measurability and integrability of the projected square -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}
open Frenet Dissipation.Gradient Oscillation.Rotor Planar
open ForceTest (Mark)
variable {R₀ W₁ W₂ : ℝ → ℝ}
  {δ : ℝ} {e₁ m₂ : ℕ → ℝ} {w v₂ : ∀ n,Axis c K (e₁ n) (m₂ n)}

namespace Marks



variable {G : TestFn} {H₄ H₅ : PhasePoint → ℝ}

def stepSize (j : ℕ) : ℝ := 1/(j+1:ℝ)
theorem step_pos (j) : 0<stepSize j := by unfold stepSize; positivity
theorem shrink (x : ℝ) :
    Tendsto (fun j => (1+stepSize j)^2*x) atTop (𝓝 x) := by
  have r : Tendsto stepSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [add_zero,one_pow,one_mul] using ((r.const_add 1).pow 2).mul_const x

def major (y z : ℕ → ℝ) (n : ℕ × ℕ) :=
  (1+stepSize n.1)*y n.2 + (1+1/stepSize n.1)*z n.2

theorem envelope {y z : ℕ → ℝ} (h : ∀ i,Compare x (y i) (z i))
    (l : ∀ ε : ℝ,0<ε → ∃ i,z i<ε) : x=⨅ n,major y z n := by
  have u (n : ℕ × ℕ) : x≤major y z n := (h n.2).upper _ (step_pos n.1)
  have b : BddBelow (Set.range (major y z)) := ⟨x,by rintro _ ⟨n,rfl⟩;exact u n⟩
  refine le_antisymm (le_ciInf u) (ge_of_tendsto' (shrink x) ?_)
  intro j
  apply le_of_forall_pos_le_add
  intro ε e
  let r := stepSize j
  let D := (2+r)*(1+1/r)
  have p : 0<r := step_pos j
  have d : 0<D := by unfold D; positivity
  obtain ⟨i,k⟩ := l _ (div_pos e d)
  have a : (2+r)*(1+1/r)*z i<ε := (lt_div_iff₀' d).mp k
  apply ciInf_le_of_le b (j,i)
  change (1+r)*y i+(1+1/r)*z i≤(1+r)^2*x+ε
  linarith only [mul_le_mul_of_nonneg_left ((h i).lower r p) (by positivity : 0≤1+r),a]

structure Cut (T : ℝ) (τ χ : ℝ → ℝ) : Prop where
  ct : Continuous χ
  pos : ∀ t∈Icc (0:ℝ) 1,0≤χ t
  loc : ∀ t∈Icc (0:ℝ) 1,χ t≠0 → t∈inside T τ

theorem Cut.cap (k : Cut T τ χ) :
    ∃ B : ℝ,0<B ∧ ∀ t∈Icc (0:ℝ) 1,χ t≤B := by
  obtain ⟨B,b⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn k.ct.continuousOn
  exact ⟨max 1 B,lt_max_of_lt_left zero_lt_one,
    fun t l => le_max_of_le_right ((le_norm_self _).trans (b _ l))⟩

theorem all_times (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν)
    (h : Continuous G) (k : Cut T τ χ) :
    ∀ᵐ t ∂clockVol,
    (∀ q : Probe, Compare (target χ G τ m₁ Y₁ Y₂ t) (approxTarget χ G τ m₁ Y₁ Y₂ q t)
      (χ t*gap T τ m₁ Y₁ Y₂ q t)) ∧
    (∀ ε : ℝ,0<ε → ∃ i,χ t*gap T τ m₁ Y₁ Y₂ (Probe.pick i) t<ε) := by
  obtain ⟨B,p,b⟩ := k.cap
  filter_upwards [target_compare v₁ d h k.pos,Probe.strict v₁ d p,
    ae_restrict_mem measurableSet_Ioc] with t u j x
  by_cases y : χ t=0
  · constructor
    · intro q
      simp only [target,approxTarget,atClock,proxy_value,y,zero_mul]
      exact ⟨le_rfl,le_rfl,le_rfl,fun r _ => by simp,fun r _ => by simp⟩
    exact fun ε l => ⟨0,by simpa only [y,zero_mul]⟩
  have i := k.loc t (Ioc_subset_Icc_self x) y
  refine ⟨u i,?_⟩
  intro ε e
  obtain ⟨n,r⟩ := (j i).2 ε e
  have a := (u i (Probe.pick n)).gap
  have v := (k.pos t (Ioc_subset_Icc_self x)).lt_of_ne (Ne.symm y)
  exact ⟨n,lt_of_le_of_lt (mul_le_mul_of_nonneg_right (b _ (Ioc_subset_Icc_self x))
    (nonneg_of_mul_nonneg_right a v)) r⟩

end Marks

end Balance
end Material
end Recovery

end

/-! ## Integrability in the clock variable of the projected square -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}
open Frenet Dissipation.Gradient Oscillation.Rotor Planar
open ForceTest (Mark)
variable {R₀ W₁ W₂ : ℝ → ℝ}
  {δ : ℝ} {e₁ m₂ : ℕ → ℝ} {w v₂ : ∀ n,Axis c K (e₁ n) (m₂ n)}

namespace Marks



variable {G : TestFn} {H₄ H₅ : PhasePoint → ℝ}

theorem raw_gap_nonneg (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν) :
    ∀ᵐ t ∂clockVol,∀ q,0≤gap T τ m₁ Y₁ Y₂ q t := by
  have one : field (fun _ => 1)=1 := by ext x;exact field_eq continuousOn_const _
  filter_upwards [d.simultaneous v₁,d.mass] with t k i q
  have r := k q.left q.right (fun _ => 1) q.hl q.hr contDiff_const (fun _ _ => zero_le_one)
  rw [one,i] at r
  exact sub_nonneg.mpr r

theorem raw_gap_int (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν) (q : Probe) :
    Integrable (gap T τ m₁ Y₁ Y₂ q) clockVol := by
  obtain ⟨A,a⟩ := margin_controls v₁ q zero_lt_one
  obtain ⟨E,e⟩ := q.estimate v₁ zero_lt_one zero_lt_one
  let K := max (max A E) 0
  have k : 0≤K := le_max_right _ _
  have r := a K (le_max_of_le_left (le_max_left _ _)) k
  have i := e K (le_max_of_le_left (le_max_right _ _)) k
  apply i.dst.mono' (gap_meas v₁ q).aestronglyMeasurable
  filter_upwards [raw_gap_nonneg v₁ d,r] with t l j
  rw [Real.norm_eq_abs,abs_of_nonneg (l q)]
  exact j

theorem measurable_target (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν)
    (h : Continuous G) (k : Cut T τ χ) :
    AEMeasurable (target χ G τ m₁ Y₁ Y₂) clockVol := by
  let y (t : ℝ) (i : ℕ) := approxTarget χ G τ m₁ Y₁ Y₂ (Probe.pick i) t
  let z (t : ℝ) (i : ℕ) := χ t*gap T τ m₁ Y₁ Y₂ (Probe.pick i) t
  have b (n : ℕ × ℕ) : AEMeasurable (fun t => major (y t) (z t) n) clockVol := by
    have r : AEMeasurable (fun t => y t n.2) clockVol :=
      (weak v₁ (proxy_ct k.ct h (Probe.pick n.2))).1.aemeasurable
    have u : AEMeasurable (fun t => z t n.2) clockVol :=
      k.ct.aemeasurable.mul (gap_meas v₁ _)
    exact (aemeasurable_const.mul r).add (aemeasurable_const.mul u)
  apply (AEMeasurable.iInf b).congr
  filter_upwards [all_times v₁ d h k] with t r
  exact (envelope (y:=y t) (z:=z t) (fun i => r.1 (Probe.pick i)) r.2).symm

theorem target_int (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν)
    (h : Continuous G) (k : Cut T τ χ) :
    Integrable (target χ G τ m₁ Y₁ Y₂) clockVol := by
  let q := Probe.pick 0
  obtain ⟨B,_,b⟩ := k.cap
  have y : Integrable (approxTarget χ G τ m₁ Y₁ Y₂ q) clockVol :=
    (weak v₁ (proxy_ct k.ct h q)).1
  have z : Integrable (fun t => χ t*gap T τ m₁ Y₁ Y₂ q t) clockVol := by
    apply (raw_gap_int v₁ d q).bdd_mul k.ct.aestronglyMeasurable (c:=B)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t i
    rw [Real.norm_eq_abs,abs_of_nonneg (k.pos t (Ioc_subset_Icc_self i))]
    exact b t (Ioc_subset_Icc_self i)
  apply ((y.const_mul (1+1:ℝ)).add (z.const_mul (1+1/1:ℝ))).mono'
    (measurable_target v₁ d h k).aestronglyMeasurable
  filter_upwards [all_times v₁ d h k] with t a
  rw [Real.norm_eq_abs,abs_of_nonneg (a.1 q).left]
  exact (a.1 q).upper _ zero_lt_one

end Marks

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Marks.all_times
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Marks.envelope
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Marks.target_int
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Marks.raw_gap_int
