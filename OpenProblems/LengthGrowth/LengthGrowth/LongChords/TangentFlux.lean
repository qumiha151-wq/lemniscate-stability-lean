import LengthGrowth.LongChords.VanishingScales

/-! # Flux limits on Lipschitz slices -/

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

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ}

theorem periodic_size (i : Continuous χ) (p : Periodic χ) (x) : |χ x|≤‖field χ‖ := by
  obtain ⟨y,k,e⟩ := Function.Periodic.exists_mem_Ico (f:=χ) p zero_lt_one x 0
  rw [zero_add] at k
  let z : Icc (0:ℝ) 1 := ⟨y,Ico_subset_Icc_self k⟩
  have b := (field χ).norm_coe_le_norm z
  rw [e,←Real.norm_eq_abs]
  rwa [field_eq i.continuousOn] at b

theorem bounded_total (a : ∀ x,|f x|≤K) : |total f|≤K := by
  rw [←Real.norm_eq_abs]
  have e : ‖total f‖≤K*|(1:ℝ)-0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => by rw [Real.norm_eq_abs]; exact a _)
  simpa using e

theorem bounded_int (i : Measurable f) (a : ∀ x,|f x|≤K) : IntervalIntegrable f volume 0 1 :=
  (intervalIntegrable_const (c:=K)).mono_fun' i.aestronglyMeasurable
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (a x))

theorem total_limit {ι : Type*} {p : Filter ι} [p.IsCountablyGenerated] {F : ι → ℝ → ℝ}
    (i : ∀ᶠ n in p,Measurable (F n))
    (j : ∀ᶠ n in p,∀ x,|F n x|≤K)
    (r : ∀ᵐ x,Tendsto (fun n => F n x) p (𝓝 (f x))) :
    Tendsto (fun n => total (F n)) p (𝓝 (total f)) :=
  intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => K)
    (i.mono fun _ l => l.aestronglyMeasurable)
    (j.mono fun _ l => Eventually.of_forall fun _ _ => (Real.norm_eq_abs _).trans_le (l _))
      intervalIntegrable_const (r.mono fun _ l _ => l)

theorem flux_limit {ι : Type*} {p : Filter ι} [p.IsCountablyGenerated] {F : ι → ℝ → ℝ}
    (u : Positive B L₁) (e : 0≤B)
    (i : ∀ᶠ n in p,Measurable (F n)) (j : ∀ᶠ n in p,∀ x,|F n x|≤K)
    (a : Measurable f) (b : ∀ x,|f x|≤K)
    (r : ∀ᵐ x,Tendsto (fun n => F n x) p (𝓝 (f x))) :
    Tendsto (fun n => flux L₁ (F n)) p (𝓝 (flux L₁ f)) := by
  let g := fun n x => |F n x-f x|
  have l : Tendsto (fun n => total (g n)) p (𝓝 0) := by
    rw [←total_const 0]
    apply total_limit (F:=g) (K:=K+K) (i.mono fun _ z => continuous_abs.measurable.comp (z.sub a))
    · filter_upwards [j] with n d
      intro x
      rw [show g n x=|F n x-f x| from rfl,abs_abs]
      exact (abs_sub _ _).trans (add_le_add (d _) (b _))
    filter_upwards [r] with x y
    simpa [g] using (y.sub (tendsto_const_nhds (x:=f x))).abs
  have t : Tendsto (fun n => 4*B*total (g n)) p (𝓝 0) := by simpa using l.const_mul (4*B)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ t
  filter_upwards [i,j] with n m h
  rw [Real.norm_eq_abs,←flux_sub u (bounded_int m h) (bounded_int a b)]
  exact flux_bound u e ((bounded_int m h).sub (bounded_int a b))

end Balance
end Material
end Recovery

end

/-! ## Unregularized tangent data via spatial dominated convergence -/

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

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ}

def fine (κ : ℝ) (χ X V : ℝ → ℝ) (x) := χ x*shell κ (deriv X x) (deriv V x)

theorem fine_meas (i : Continuous χ) (κ X V) : Measurable (fine κ χ X V) := by
  have a := measurable_deriv X
  have b := measurable_deriv V
  exact i.measurable.mul (Real.continuous_sqrt.measurable.comp
    (Real.continuous_sqrt.measurable.comp (((a.pow_const 2).add (b.pow_const 2)).add measurable_const)))

theorem edge_bound (d : Slice C X V) (i : Continuous χ) (l : Periodic χ) (κ h x) :
    |edge κ h χ X V x|≤‖field χ‖*roof C κ := by
  rw [edge,abs_mul,abs_of_nonneg (shell_nonneg _ _ _)]
  exact mul_le_mul (periodic_size i l x) (d.roof _ _ _) (shell_nonneg _ _ _) (norm_nonneg _)

theorem fine_bound (d : Slice C X V) (i : Continuous χ) (l : Periodic χ) (κ x) :
    |fine κ χ X V x|≤‖field χ‖*roof C κ := by
  rw [fine,abs_mul,abs_of_nonneg (shell_nonneg _ _ _)]
  exact mul_le_mul (periodic_size i l x)
    (shell_cap (short_deriv d.cap d.one _) (short_deriv d.cap d.two _) _) (shell_nonneg _ _ _)
    (norm_nonneg _)

theorem edge_point (d : Slice C X V) (κ χ) :
    ∀ᵐ x,Tendsto (fun h => edge κ h χ X V x) (𝓝[>] 0) (𝓝 (fine κ χ X V x)) := by
  filter_upwards [(LocAC.lip d.one).ae,(LocAC.lip d.two).ae] with x a b
  exact ((((secant_limit a).pow 2).add ((secant_limit b).pow 2)).add_const (κ^2)).sqrt.sqrt.const_mul _

theorem edge_total (d : Slice C X V) (i : Continuous χ) (l : Periodic χ) (κ) :
    Tendsto (fun h => total (edge κ h χ X V)) (𝓝[>] 0) (𝓝 (total (fine κ χ X V))) :=
  total_limit (Eventually.of_forall fun h =>
    (edge_ct i d.one.continuous d.two.continuous κ h).measurable)
    (Eventually.of_forall (edge_bound d i l κ)) (edge_point d _ _)

theorem edge_flux (d : Slice C X V) (i : Continuous χ) (l : Periodic χ) (κ)
    (p : Positive B L₁) (b : 0≤B) :
    Tendsto (fun h => flux L₁ (edge κ h χ X V)) (𝓝[>] 0) (𝓝 (flux L₁ (fine κ χ X V))) :=
  flux_limit p b (Eventually.of_forall fun h =>
    (edge_ct i d.one.continuous d.two.continuous κ h).measurable)
    (Eventually.of_forall (edge_bound d i l κ)) (fine_meas i _ _ _) (fine_bound d i l κ) (edge_point d _ _)

end Balance
end Material
end Recovery

end

/-! ## Removing regularization in the spatial flux -/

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

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ}

theorem roof_mono (d : 0≤κ) (u : κ≤1) (C) : roof C κ≤roof C 1 :=
  Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (add_le_add le_rfl (pow_le_pow_left₀ d u 2)))

theorem fine_point (X V χ : ℝ → ℝ) (x) :
    Tendsto (fun κ => fine κ χ X V x) (𝓝[>] 0) (𝓝 (fine 0 χ X V x)) := by
  have v : Continuous (fun κ => fine κ χ X V x) := by unfold fine shell;fun_prop
  exact (v.tendsto _).mono_left nhdsWithin_le_nhds

theorem small_pos : ∀ᶠ r in 𝓝[>] (0:ℝ),r∈Ioc 0 1 := Ioc_mem_nhdsGT zero_lt_one

theorem fine_total (d : Slice C X V) (i : Continuous χ) (l : Periodic χ) :
    Tendsto (fun κ => total (fine κ χ X V)) (𝓝[>] 0) (𝓝 (total (fine 0 χ X V))) := by
  apply total_limit (K:=‖field χ‖*roof C 1)
    (Eventually.of_forall fun κ => fine_meas i κ X V) _ (Eventually.of_forall (fine_point X V χ))
  filter_upwards [small_pos] with κ p
  exact fun x => (fine_bound d i l κ x).trans
    (mul_le_mul_of_nonneg_left (roof_mono p.1.le p.2 C) (norm_nonneg _))

theorem fine_flux (d : Slice C X V) (i : Continuous χ) (l : Periodic χ) (p : Positive B L₁) (b : 0≤B) :
    Tendsto (fun κ => flux L₁ (fine κ χ X V)) (𝓝[>] 0) (𝓝 (flux L₁ (fine 0 χ X V))) := by
  have j {κ} (q : κ∈Icc (0:ℝ) 1) (x) : |fine κ χ X V x|≤‖field χ‖*roof C 1 :=
    (fine_bound d i l _ x).trans (mul_le_mul_of_nonneg_left (roof_mono q.1 q.2 C) (norm_nonneg _))
  exact flux_limit p b (Eventually.of_forall fun κ => fine_meas i κ X V)
    (small_pos.mono fun _ u => j (Ioc_subset_Icc_self u)) (fine_meas i 0 X V)
    (j (left_mem_Icc.mpr zero_le_one)) (Eventually.of_forall (fine_point X V χ))

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.periodic_size
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.bounded_total
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.bounded_int
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.total_limit
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.flux_limit
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.fine_meas
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.edge_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.fine_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.edge_point
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.edge_total
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.edge_flux
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.roof_mono
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.fine_point
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.small_pos
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.fine_total
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.fine_flux
