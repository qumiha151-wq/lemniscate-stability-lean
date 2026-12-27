import LengthGrowth.LongChords.TangentFlux

/-! # Recover the mean loss from backward chords -/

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

def tilt (κ u v a b : ℝ) := sensitivity κ u v*a+sensitivity κ v u*b
def sweep (κ h : ℝ) (χ X V : ℝ → ℝ) (x) :=
  χ (x-h)*tilt κ (secant (-h) X x) (secant (-h) V x) (deriv X x) (deriv V x)
def tangentWork (κ : ℝ) (χ X V : ℝ → ℝ) (x) :=
  χ x*tilt κ (deriv X x) (deriv V x) (deriv X x) (deriv V x)
def offset (κ : ℝ) (χ X V : ℝ → ℝ) :=
  total (fine κ χ X V)/2-total (tangentWork κ χ X V)

theorem secant_flip (h X x) : secant h X (x-h)=secant (-h) X x := by
  rw [secant,secant,sub_add_cancel,←sub_eq_add_neg,div_neg,←neg_div,neg_sub]

theorem packet_total (d : Slice C X V) (i : Continuous χ) (l : Periodic χ) (k : 0<κ) (p : 0<h) :
    total (packet κ h χ X V)=total (sweep κ h χ X V) := by
  have b := sample_loop l d.left d.right κ h
  rw [packet,back_total (sample_int k i d.one d.two h) b h,←total_shift b (-h),←total_scale]
  congr 1
  funext x
  simp only [sweep,←sub_eq_add_neg,sample,momentum,sub_add_cancel,secant_flip,
    mul_div_cancel₀ _ p.ne',tilt]
  ring

theorem back_secant (a : DifferentiableAt ℝ X x) :
    Tendsto (fun h => secant (-h) X x) (𝓝[>] 0) (𝓝 (deriv X x)) := by
  have i : Tendsto (fun h => -h) (𝓝[>] (0:ℝ)) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have v : Tendsto (fun h => h) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    exact ⟨by simpa using v.neg,small_pos.mono fun _ p => neg_ne_zero.mpr p.1.ne'⟩
  simpa only [Function.comp_def,secant,smul_eq_mul,inv_mul_eq_div] using
    a.hasDerivAt.tendsto_slope_zero.comp i

theorem sensitivity_limit {ι : Type*} {p : Filter ι} {u v : ι → ℝ} (k : 0<κ)
    (l : Tendsto u p (𝓝 a)) (r : Tendsto v p (𝓝 b)) :
    Tendsto (fun x => sensitivity κ (u x) (v x)) p (𝓝 (sensitivity κ a b)) :=
  (sensitivity_ct k (show Continuous (Prod.fst : ℝ × ℝ → ℝ) from continuous_fst) continuous_snd).tendsto (a,b)
    |>.comp (l.prodMk_nhds r)

theorem sweep_point (d : Slice C X V) (i : Continuous χ) (k : 0<κ) :
    ∀ᵐ x,Tendsto (fun h => sweep κ h χ X V x) (𝓝[>] 0) (𝓝 (tangentWork κ χ X V x)) := by
  filter_upwards [(LocAC.lip d.one).ae,(LocAC.lip d.two).ae] with x a b
  have l : Tendsto (fun h => x-h) (𝓝[>] (0:ℝ)) (𝓝 x) := by
    have z : Tendsto (fun h => h) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using z.const_sub x
  exact ((i.tendsto _).comp l).mul
    (((sensitivity_limit k (back_secant a) (back_secant b)).mul_const _).add
      ((sensitivity_limit k (back_secant b) (back_secant a)).mul_const _))

end Balance
end Material
end Recovery

end

/-! ## Limit of the mean term at a possibly singular slice -/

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

theorem tilt_cap (k : 0<κ) (u v) (i : |a|≤C) (j : |b|≤C) :
    |tilt κ u v a b|≤C/√κ := by
  rw [tilt]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  apply (add_le_add
    (mul_le_mul (sensitivity_bound k _ _) i (abs_nonneg _) (by positivity))
    (mul_le_mul (sensitivity_bound k _ _) j (abs_nonneg _) (by positivity))).trans
  apply le_of_eq
  field_simp
  ring

theorem tilt_meas (κ) {a b : ℝ → ℝ} (s : Measurable f) (t : Measurable g)
    (i : Measurable a) (j : Measurable b) :
    Measurable (fun x => tilt κ (f x) (g x) (a x) (b x)) := by
  have z {u v : ℝ → ℝ} (c : Measurable u) (d : Measurable v) :
      Measurable (fun x => sensitivity κ (u x) (v x)) := by
    have e : Measurable (fun x => shell κ (u x) (v x)) :=
      Real.continuous_sqrt.measurable.comp (Real.continuous_sqrt.measurable.comp
        (((c.pow_const 2).add (d.pow_const 2)).add measurable_const))
    exact c.div (measurable_const.mul (e.pow_const 3))
  exact ((z s t).mul i).add ((z t s).mul j)

theorem sweep_bound (d : Slice C X V) (i : Continuous χ) (l : Periodic χ) (k : 0<κ) (h x) :
    |sweep κ h χ X V x|≤‖field χ‖*(C/√κ) := by
  rw [sweep,abs_mul]
  exact mul_le_mul (periodic_size i l _)
    (tilt_cap k _ _ (short_deriv d.cap d.one _) (short_deriv d.cap d.two _))
      (abs_nonneg _) (norm_nonneg _)

theorem sweep_meas (d : Slice C X V) (i : Continuous χ) (κ h) :
    Measurable (sweep κ h χ X V) :=
  (i.comp (continuous_id.sub continuous_const)).measurable.mul
    (tilt_meas κ (secant_cont d.one.continuous _).measurable (secant_cont d.two.continuous _).measurable
      (measurable_deriv _) (measurable_deriv _))

theorem packet_limit (d : Slice C X V) (i : Continuous χ) (l : Periodic χ) (k : 0<κ) :
    Tendsto (fun h => total (packet κ h χ X V)) (𝓝[>] 0) (𝓝 (total (tangentWork κ χ X V))) :=
  (total_limit (Eventually.of_forall (sweep_meas d i κ))
    (Eventually.of_forall (sweep_bound d i l k)) (sweep_point d i k)).congr'
    (small_pos.mono fun _ p => (packet_total d i l k p.1).symm)

theorem mean_limit (d : Slice C X V) (i : Continuous χ) (l : Periodic χ) (k : 0<κ) :
    Tendsto (fun h => defectMean κ h χ X V) (𝓝[>] 0) (𝓝 (offset κ χ X V)) :=
  ((edge_total d i l κ).div_const _).sub (packet_limit d i l k)

theorem mean_bound (d : Slice C X V) (i : Continuous χ) (l : Periodic χ) (k : 0<κ) (p : 0<h) :
    |defectMean κ h χ X V|≤‖field χ‖*roof C κ/2+‖field χ‖*(C/√κ) := by
  rw [defectMean,packet_total d i l k p]
  apply (abs_sub _ _).trans
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact add_le_add (div_le_div_of_nonneg_right (bounded_total (edge_bound d i l κ h)) (by norm_num))
    (bounded_total (sweep_bound d i l k h))

end Balance
end Material
end Recovery

end

/-! ## The mean defect vanishes when regularization is removed -/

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

theorem tilt_error (k : 0<κ) (a b) :
    |shell κ a b/2-tilt κ a b a b|≤√κ/2 := by
  have z := shell_pos k a b
  have v : shell κ a b/2-tilt κ a b a b=κ^2/(2*shell κ a b^3) := by
    unfold tilt sensitivity
    rw [flip_shell κ b a]
    field_simp
    linear_combination shell_pow κ a b
  have e := floor_shell κ a b
  rw [abs_of_pos k] at e
  rw [v,abs_of_nonneg (by positivity : 0≤κ^2/(2*shell κ a b^3))]
  apply (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (show 2*√κ^3≤2*shell κ a b^3 by gcongr)).trans
  apply le_of_eq
  field_simp
  rw [show 4=2*2 by decide,pow_mul,Real.sq_sqrt k.le]

theorem tangent_int (d : Slice C X V) (i : Continuous χ) (l : Periodic χ) (k : 0<κ) :
    IntervalIntegrable (tangentWork κ χ X V) volume 0 1 := by
  have r := measurable_deriv X
  have s := measurable_deriv V
  apply bounded_int (f:=tangentWork κ χ X V) (K:=‖field χ‖*(C/√κ)) (i.measurable.mul (tilt_meas κ r s r s))
  intro x
  rw [tangentWork,abs_mul]
  exact mul_le_mul (periodic_size i l _)
    (tilt_cap k _ _ (short_deriv d.cap d.one _) (short_deriv d.cap d.two _))
      (abs_nonneg _) (norm_nonneg _)

theorem offset_bound (d : Slice C X V) (i : Continuous χ) (l : Periodic χ) (k : 0<κ) :
    |offset κ χ X V|≤‖field χ‖*(√κ/2) := by
  have v := bounded_int (fine_meas i κ X V) (fine_bound d i l κ)
  have r : offset κ χ X V=total (fun x => fine κ χ X V x/2-tangentWork κ χ X V x) := by
    unfold offset total
    rw [intervalIntegral.integral_sub (v.div_const 2) (tangent_int d i l k),intervalIntegral.integral_div]
  rw [r]
  apply bounded_total
  intro x
  rw [fine,tangentWork,mul_div_assoc,←mul_sub,abs_mul]
  exact mul_le_mul (periodic_size i l _) (tilt_error k _ _) (abs_nonneg _) (norm_nonneg _)

theorem offset_zero (d : Slice C X V) (i : Continuous χ) (l : Periodic χ) :
    Tendsto (fun κ => offset κ χ X V) (𝓝[>] 0) (𝓝 0) := by
  have z : Tendsto (fun κ => ‖field χ‖*(√κ/2)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have c : Continuous (fun κ : ℝ => ‖field χ‖*(√κ/2)) :=
      continuous_const.mul (Real.continuous_sqrt.div_const _)
    simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ z
  filter_upwards [small_pos] with κ k
  rw [sub_zero,Real.norm_eq_abs]
  exact offset_bound d i l k.1

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.secant_flip
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.packet_total
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.back_secant
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.sensitivity_limit
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.sweep_point
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.tilt_cap
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.tilt_meas
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.sweep_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.sweep_meas
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.packet_limit
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.mean_limit
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.mean_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.tilt_error
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.tangent_int
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.offset_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.offset_zero
