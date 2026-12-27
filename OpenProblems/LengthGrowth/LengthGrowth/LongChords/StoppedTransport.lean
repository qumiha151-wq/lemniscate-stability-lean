import LengthGrowth.LongChords.TangentMean

/-! # Localized control through times of zero physical speed -/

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

theorem joint_total (a : Continuous (Function.uncurry F)) :
    Continuous (fun t => total (F t)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous a continuous_const

theorem joint_secant (a : Continuous (Function.uncurry Y)) (h) :
    Continuous (fun z : ℝ × ℝ => secant h (Y z.1) z.2) :=
  ((a.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub a).div_const _

theorem joint_edge (a : Continuous (Function.uncurry Y₁)) (b : Continuous (Function.uncurry Y₂))
    (i : Continuous χ) (κ h) :
    Continuous (Function.uncurry (fun t => edge κ h χ (Y₁ t) (Y₂ t))) :=
  (i.comp continuous_snd).mul (shell_cont (joint_secant a h) (joint_secant b h) κ)

theorem joint_flux (u : Distribution u₁ τ m₁ ν) (a : Continuous (Function.uncurry F)) :
    AEMeasurable (fun t => flux (ν t) (F t)) clockVol := by
  have b : Continuous (Function.uncurry (fun t => potentialOf (F t))) :=
    (continuous_snd.mul ((joint_total a).comp continuous_fst)).sub (cont_prim a)
  exact (moving_meas u (field_joint b)).sub
    ((functional_meas u 1).mul (joint_total b).aemeasurable)

def swept (κ h r : ℝ) (χ X V : ℝ → ℝ) (x) :=
  χ (x-h)*tilt κ (secant (-h) X x) (secant (-h) V x) (secant r X x) (secant r V x)

theorem joint_swept (a : Continuous (Function.uncurry Y₁)) (b : Continuous (Function.uncurry Y₂))
    (i : Continuous χ) (k : 0<κ) (h r) :
    Continuous (Function.uncurry (fun t => swept κ h r χ (Y₁ t) (Y₂ t))) :=
  (i.comp (continuous_snd.sub continuous_const)).mul
    (((sensitivity_ct k (joint_secant a (-h)) (joint_secant b (-h))).mul (joint_secant a r)).add
      ((sensitivity_ct k (joint_secant b (-h)) (joint_secant a (-h))).mul (joint_secant b r)))

theorem swept_limit (d : Slice C X V) (i : Continuous χ) (l : Periodic χ) (k : 0<κ) (h : ℝ) :
    Tendsto (fun r => total (swept κ h r χ X V)) (𝓝[>] 0) (𝓝 (total (sweep κ h χ X V))) := by
  have a (r) : Continuous (swept κ h r χ X V) :=
    (joint_swept (Y₁:=fun _ => X) (Y₂:=fun _ => V) (d.one.continuous.comp continuous_snd)
      (d.two.continuous.comp continuous_snd) i k h r).comp ((continuous_const (y:=0)).prodMk continuous_id)
  apply total_limit (K:=‖field χ‖*(C/√κ)) (Eventually.of_forall fun r => (a r).measurable)
  · apply Eventually.of_forall
    intro r x
    rw [swept,abs_mul]
    exact mul_le_mul (periodic_size i l _)
      (tilt_cap k _ _ (short_edge d.cap d.one _ _) (short_edge d.cap d.two _ _))
        (abs_nonneg _) (norm_nonneg _)
  filter_upwards [(LocAC.lip d.one).ae,(LocAC.lip d.two).ae] with x u v
  exact (((secant_limit u).const_mul _).add ((secant_limit v).const_mul _)).const_mul _

theorem mean_meas (a : Continuous (Function.uncurry Y₁)) (b : Continuous (Function.uncurry Y₂))
    (d : ∀ t,Slice C (Y₁ t) (Y₂ t)) (i : Continuous χ) (l : Periodic χ) (k : 0<κ) (p : 0<h) :
    Measurable (fun t => defectMean κ h χ (Y₁ t) (Y₂ t)) := by
  have e : Measurable (fun t => total (sweep κ h χ (Y₁ t) (Y₂ t))) :=
    measurable_of_tendsto_metrizable' (𝓝[>] 0)
      (fun r => (joint_total (joint_swept a b i k h r)).measurable)
      (tendsto_pi_nhds.mpr fun t => swept_limit (d t) i l k h)
  simp only [defectMean,packet_total (d _) i l k p]
  exact ((joint_total (joint_edge a b i κ h)).measurable.div_const _).sub e

end Balance
end Material
end Recovery

end

/-! ## Both limits of the corrected rate on stopped time -/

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

def heldRate (κ h L C B : ℝ) (χ : ℝ → ℝ) (m : ℝ) (L₁ : Field → ℝ) (X V : ℝ → ℝ) :=
  (L₁ 1*defectMean κ h χ X V-flux L₁ (edge κ h (deriv χ) X V)+(L*(C/√κ)*h)*B)/√m

def heldStep (κ : ℝ) (χ : ℝ → ℝ) (m : ℝ) (L₁ : Field → ℝ) (X V : ℝ → ℝ) :=
  (L₁ 1*offset κ χ X V-flux L₁ (fine κ (deriv χ) X V))/√m

def carry (χ : ℝ → ℝ) (m : ℝ) (L₁ : Field → ℝ) (X V : ℝ → ℝ) :=
  -flux L₁ (fine 0 (deriv χ) X V)/√m

theorem stopped_le (d : Slice C X V) (u : Positive B L₁) (p : 0<m)
    (k : 0<κ) (r : 0<h) (i : ContDiff ℝ 1 χ) (l : Periodic χ) (n : ∀ x,0≤χ x)
    {L : NNReal} (e : LipschitzWith L χ) :
    chordRate κ h χ m L₁ X V 0 0-h*(1/√m*deriv (credit κ X V χ L₁) h)≤
      heldRate κ h L C B χ m L₁ X V := by
  have z := local_cost d k r u e n
  have v : exertion κ h χ X V 0 0=0 := by simp [exertion,pair]
  rw [heldRate,le_div_iff₀ (Real.sqrt_pos.mpr p),mul_comm, mul_sub,
    split_rate u k i l d.one d.two d.left d.right p,v,mul_zero,add_zero]
  have c : ∀ x,√m*(h*(1/√m*x))=h*x := by
    intro x
    have := Real.sqrt_pos.mpr p
    field_simp
  rw [c]
  linarith only [z]

theorem held_limit (d : Slice C X V) (u : Positive B L₁) (b : 0≤B)
    (k : 0<κ) (i : ContDiff ℝ 1 χ) (l : Periodic χ) (L m) :
    Tendsto (fun h => heldRate κ h L C B χ m L₁ X V) (𝓝[>] 0) (𝓝 (heldStep κ χ m L₁ X V)) := by
  have r := edge_flux d (i.continuous_deriv le_rfl) (deriv_loop l) κ u b
  have j := (mean_limit d i.continuous l k).const_mul (L₁ 1)
  have z : Tendsto (fun h => h) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [mul_zero,zero_mul,add_zero] using!
    ((j.sub r).add ((z.const_mul (L*(C/√κ))).mul_const B)).div_const (√m)

theorem held_end (d : Slice C X V) (u : Positive B L₁) (b : 0≤B)
    (i : ContDiff ℝ 1 χ) (l : Periodic χ) (m) :
    Tendsto (fun κ => heldStep κ χ m L₁ X V) (𝓝[>] 0) (𝓝 (carry χ m L₁ X V)) := by
  have a := fine_flux d (i.continuous_deriv le_rfl) (deriv_loop l) u b
  have j := (offset_zero d i.continuous l).const_mul (L₁ 1)
  simpa only [mul_zero,zero_sub] using! (j.sub a).div_const (√m)

end Balance
end Material
end Recovery

end

/-! ## Dominating constants on the stopped set for each of the two limits -/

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

theorem flux_size (u : Positive B L₁) (b : 0≤B)
    (i : IntervalIntegrable f volume 0 1) (n : ∀ x,|f x|≤D) :
    |flux L₁ f|≤4*B*D := by
  have a : norm₁ f≤D := (le_abs_self _).trans
    (bounded_total (f:=fun x => |f x|) fun x => by rw [abs_abs];exact n x)
  exact (flux_bound u b i).trans (mul_le_mul_of_nonneg_left a (by positivity))

theorem over_root (p : 0<m) (v : 1/m≤K) (q : |x|≤D) :
    |x/√m|≤D*√K := by
  rw [abs_div,abs_of_pos (Real.sqrt_pos.mpr p),div_eq_mul_one_div]
  exact mul_le_mul q (recip_sqrt p v) (by positivity) ((abs_nonneg _).trans q)

def heldBudget (κ L C K B : ℝ) (χ : ℝ → ℝ) :=
  (B*(‖field χ‖*roof C κ/2+‖field χ‖*(C/√κ))+
    4*B*(‖field (deriv χ)‖*roof C κ)+|L*(C/√κ)| *B)*√K

theorem held_budget (d : Slice C X V) (u : Positive B L₁) (b : 0≤B) (p : 0<m) (v : 1/m≤K)
    (i : ContDiff ℝ 1 χ) (l : Periodic χ) (k : 0<κ) (r : h∈Ioc (0:ℝ) 1) (L) :
    |heldRate κ h L C B χ m L₁ X V|≤heldBudget κ L C K B χ := by
  have e : |L₁ 1|≤B := by simpa using u.bound 1
  have a := i.continuous_deriv le_rfl
  apply over_root p v
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add (mul_le_mul e (mean_bound d i.continuous l k r.1) (abs_nonneg _) b)
      (flux_size u b ((edge_ct a d.one.continuous d.two.continuous κ h).intervalIntegrable _ _)
        (edge_bound d a (deriv_loop l) κ h))
  rw [abs_mul,abs_mul,abs_of_pos r.1,abs_of_nonneg b]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) r.2) b

def heldFinal (C K B : ℝ) (χ : ℝ → ℝ) :=
  (B*(‖field χ‖*(1/2))+4*B*(‖field (deriv χ)‖*roof C 1))*√K

theorem held_final (d : Slice C X V) (u : Positive B L₁) (b : 0≤B) (p : 0<m) (v : 1/m≤K)
    (i : ContDiff ℝ 1 χ) (l : Periodic χ) (k : κ∈Ioc (0:ℝ) 1) :
    |heldStep κ χ m L₁ X V|≤heldFinal C K B χ := by
  have e : |L₁ 1|≤B := by simpa using u.bound 1
  have a := i.continuous_deriv le_rfl
  have z := fine_bound d a (deriv_loop l) κ
  apply over_root p v
  apply (abs_sub _ _).trans
  rw [abs_mul]
  apply add_le_add
  · apply mul_le_mul e _ (abs_nonneg _) b
    apply (offset_bound d i.continuous l k.1).trans
    have r := Real.sqrt_le_sqrt k.2
    rw [Real.sqrt_one] at r
    gcongr
  exact flux_size u b (bounded_int (fine_meas a _ _ _) z)
    (fun x => (z x).trans (mul_le_mul_of_nonneg_left (roof_mono k.1.le k.2 C) (norm_nonneg _)))

end Balance
end Material
end Recovery

end

/-! ## Measurability of the upper bound on stopped slices -/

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

theorem held_meas (u : Distribution u₁ τ m₁ ν) (z : AbsolutelyContinuousOnInterval m₁ 0 1)
    (a : Continuous (Function.uncurry Y₁)) (b : Continuous (Function.uncurry Y₂))
    (d : ∀ t,Slice C (Y₁ t) (Y₂ t)) (i : ContDiff ℝ 1 χ) (l : Periodic χ) (k : 0<κ) (p : 0<h) (L B) :
    AEMeasurable (fun t => heldRate κ h L C B χ (m₁ t) (ν t) (Y₁ t) (Y₂ t)) clockVol := by
  have r := z.continuousOn
  rw [uIcc_of_le zero_le_one] at r
  have e : AEMeasurable m₁ clockVol :=
    (r.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc
  have m := (functional_meas u 1).mul (mean_meas a b d i.continuous l k p).aemeasurable
  have j := joint_flux u (joint_edge a b (i.continuous_deriv le_rfl) κ h)
  exact ((m.sub j).add aemeasurable_const).div (Real.continuous_sqrt.measurable.comp_aemeasurable e)

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.joint_total
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.joint_secant
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.joint_edge
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.joint_flux
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.joint_swept
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.swept_limit
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.mean_meas
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.stopped_le
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.held_limit
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.held_end
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.flux_size
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.over_root
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.held_budget
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.held_final
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.held_meas
