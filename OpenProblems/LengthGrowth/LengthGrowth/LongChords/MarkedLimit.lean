import LengthGrowth.LongChords.MarkedSlices

/-! # Convergence of marked material measures to the uniform orbit law -/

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



abbrev TestFn := ℝ × ℝ × Mark → ℝ

def decorate (t : ℝ) (G : TestFn) (v : Input) :=
  G (t,v.1.1,tag v.2.1 v.2.2.1 v.2.2.2 v.1.2)

theorem decorate_ct {G : TestFn} (h : Continuous G) (t) :
    Continuous (decorate t G) := by
  have k : Continuous (fun v : Input => (t,v.1.1,tag v.2.1 v.2.2.1 v.2.2.2 v.1.2)) := by
    clear h G
    simp only [tag,n1,n2,Complex.mk_eq_add_mul_I]
    fun_prop
  exact h.comp k

def kernel (R₀ W₁ W₂ : ℝ → ℝ) (x : ℝ) (z : PhasePoint) :=
  tag (R₀ x) (W₁ x/R₀ x^2) (W₂ x/R₀ x^2) z

def sample (u₁ : Batch ps c C) (G : TestFn) (n : ℕ) (t : ℝ) :=
  ∫ x,(movingFrame u₁ first n t).g x*G (tagged u₁ n (trim t,x)) ∂clockVol

def law (m : ℝ) (R₀ W₁ W₂ : ℝ → ℝ) (t : ℝ) (G : TestFn) :=
  ∫ x,avg (fun z => G (t,x,kernel R₀ W₁ W₂ x z))*density m R₀ x ∂clockVol

def atClock (m₁ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (G : TestFn) (t : ℝ) :=
  law (m₁ t) (limitRoot m₁ Y₁ Y₂ t) (limit1 m₁ Y₁ Y₂ t) (limit2 m₁ Y₁ Y₂ t) t G

theorem stamp_frame (u₁ : Batch ps c C) (n t x) :
    stamped u₁ n (trim t) x =
      tag ((movingFrame u₁ first n t).root x) ((movingFrame u₁ first n t).direction x)
        ((movingFrame u₁ second n t).direction x) (phaseAt (movingFrame u₁ first n t) x) := by
  have p : (movingFrame u₁ first n t).Aligned (movingFrame u₁ second n t) :=
    frame_aligned u₁ n _ (trim_mem t)
  rw [matches_frame p]
  rfl

theorem averaged (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) {G : TestFn} (h : Continuous G)
    (t : ℝ) (d : ∀ n,(ps n).loss ((ps n).phys (trim t))≤D) :
    Tendsto (fun n => sample u₁ G n t) atTop (𝓝 (atClock m₁ Y₁ Y₂ G (trim t))) := by
  have p := v₁.paired (trim_mem t) (r₁:=fun _ => trim t)
    (fun _ => trim_mem t) tendsto_const_nhds d
  have r := directions_slow p
  have j := plug_limit p.sample (decorate_ct h (trim t)) p.sample.root r.1 r.2
  apply j.congr'
  refine Eventually.of_forall fun n => ?_
  unfold sample tagged
  simp only [trim_eq (trim_mem t),stamp_frame]
  rfl

theorem sample_ct (u₁ : Batch ps c C) {G : TestFn} (h : Continuous G) (n) :
    Continuous (sample u₁ G n) := by
  have a : Continuous (fun z : ℝ × ℝ => G (tagged u₁ n (trim z.1,z.2))) :=
    h.comp ((tagged_ct u₁ n).comp ((trim_ct.comp continuous_fst).prodMk continuous_snd))
  have i := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) (f:=fun t x => (movingFrame u₁ first n t).g x*G (tagged u₁ n (trim t,x)))
      ((moving_g_ct u₁ first n).mul a) 0 1
  simp only [intervalIntegral.integral_of_le zero_le_one] at i
  exact i

end Marks

end Balance
end Material
end Recovery

end

/-! ## Weak convergence of the marked measures -/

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



variable {G : TestFn}

theorem cap (h : Continuous G) (c M : ℝ) :
    ∃ B : ℝ,0≤B ∧ ∀ t∈Icc (0:ℝ) 1,∀ x∈Icc (0:ℝ) 1,∀ y∈ForceTest.box c M,|G (t,x,y)|≤B := by
  have i := (isCompact_Icc (a:=(0:ℝ)) (b:=1))
  obtain ⟨B,k⟩ := (i.prod (i.prod (ForceTest.compact c M))).exists_bound_of_continuousOn
    h.continuousOn
  exact ⟨max 0 B,le_max_left _ _,fun t e x j y l => le_max_of_le_right
    ((Real.norm_eq_abs _).symm.trans_le (k (t,x,y) ⟨e,j,l⟩))⟩

theorem in_box (u₁ : Batch ps c C) (n t x) :
    stamped u₁ n (trim t) x ∈ ForceTest.box c M :=
  ForceTest.mark_mem (u₁.annulus n) (u₁.small n) ((ps n).within (trim_mem t)) _

theorem sample_bound (u₁ : Batch ps c C) (h : Continuous G) (b : 0≤B)
    (k : ∀ t∈Icc (0:ℝ) 1,∀ x∈Icc (0:ℝ) 1,∀ y∈ForceTest.box c M,|G (t,x,y)|≤B)
    (n t) : |sample u₁ G n t|≤B*bound c M := by
  let a := movingFrame u₁ first n t
  have e : Continuous (fun x => G (tagged u₁ n (trim t,x))) :=
    h.comp ((tagged_ct u₁ n).comp (continuous_const.prodMk continuous_id))
  have j : Integrable (fun x => a.g x*G (tagged u₁ n (trim t,x))) clockVol :=
    ((a.cg.mul e).intervalIntegrable 0 1).1
  have i : Integrable a.g clockVol := (a.cg.intervalIntegrable 0 1).1
  apply abs_integral_le_integral_abs.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left a.length b)
  rw [integral_one,←integral_const_mul]
  apply integral_mono_ae j.abs (i.const_mul B)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x l
  change |a.g x*G (tagged u₁ n (trim t,x))|≤B*a.g x
  rw [abs_mul,abs_of_nonneg (a.pg' x).le,mul_comm]
  exact mul_le_mul_of_nonneg_right
    (k _ (trim_mem t) _ (Ioc_subset_Icc_self l) _ (in_box u₁ n (trim t) x)) (a.pg' x).le

/-- Weak convergence of the actual marked mass, localized to arbitrary measurable clock sets. -/
theorem weak (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (h : Continuous G) :
    Integrable (fun t => atClock m₁ Y₁ Y₂ G t*deriv τ t) clockVol ∧
    ∀ S : Set ℝ, MeasurableSet S →
      Tendsto (fun n => ∫ t in S,sample u₁ G n t*weights ps n t ∂clockVol) atTop
        (𝓝 (∫ t in S,atClock m₁ Y₁ Y₂ G t*deriv τ t ∂clockVol)) := by
  obtain ⟨B,b,k⟩ := cap h c M
  apply v₁.clock.pass (Z₀:=sample u₁ G) (V₀:=atClock m₁ Y₁ Y₂ G)
    (C:=B*bound c M) _ (sample_ct u₁ h)
  refine ⟨fun n t => (ps n).speed_bounds (trim t),?_,?_⟩
  · intro n t
    rw [Real.dist_eq,sub_zero]
    exact sample_bound u₁ h b k n t
  intro t _ d j o r
  exact averaged (v₁.subsequence o) h t (fun n => (ps (j n)).loss_bound d (r n))

end Marks

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Marks.averaged
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Marks.sample_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Marks.weak
