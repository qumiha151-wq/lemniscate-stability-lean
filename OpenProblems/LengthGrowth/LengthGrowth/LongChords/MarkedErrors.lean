import LengthGrowth.LongChords.OrbitProjection

/-! # Finite and limiting squared tests and common bounds -/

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

def proxy (χ : ℝ → ℝ) (G : TestFn) (q : Probe) : TestFn :=
  fun y => χ y.1*(response q.left q.right y.2.1 y.2.2-G y)^2

theorem proxy_ct (u : Continuous χ) (h : Continuous G) (q : Probe) :
    Continuous (proxy χ G q) :=
  (u.comp continuous_fst).mul ((((response_ct q.hl.continuous q.hr.continuous).comp
    continuous_snd).sub h).pow 2)

theorem proxy_value (χ : ℝ → ℝ) (G : TestFn) (q : Probe)
    (m : ℝ) (R₀ W₁ W₂ : ℝ → ℝ) (t : ℝ) :
    law m R₀ W₁ W₂ t (proxy χ G q)=χ t*(∫ x,trialSquare m R₀ W₁ W₂ G t q x ∂clockVol) := by
  rw [←integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [proxy,trialSquare,localSquare,deviationAt,avg,response,intervalIntegral.integral_const_mul,
    mul_div_assoc,mul_assoc]

def target (χ : ℝ → ℝ) (G : TestFn) (τ m₁ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (t) :=
  χ t*(∫ x,optimalSquare (m₁ t) (limitRoot m₁ Y₁ Y₂ t) (limit1 m₁ Y₁ Y₂ t)
    (limit2 m₁ Y₁ Y₂ t) G t x ∂clockVol)*deriv τ t

def approxTarget (χ : ℝ → ℝ) (G : TestFn) (τ m₁ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ)
    (q : Probe) (t) := atClock m₁ Y₁ Y₂ (proxy χ G q) t*deriv τ t

def gap (T : ℝ) (τ m₁ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (q : Probe) (t) :=
  rateLoss T m₁ τ t-deriv τ t*q.atLimit m₁ Y₁ Y₂ t

theorem target_compare (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν)
    (h : Continuous G) (k : ∀ t∈Icc (0:ℝ) 1,0≤χ t) :
    ∀ᵐ t ∂clockVol, t∈inside T τ → ∀ q : Probe,
      Compare (target χ G τ m₁ Y₁ Y₂ t) (approxTarget χ G τ m₁ Y₁ Y₂ q t)
        (χ t*gap T τ m₁ Y₁ Y₂ q t) := by
  have one : field (fun _ => 1)=1 := by ext x;exact field_eq continuousOn_const _
  filter_upwards [interior_exact v₁ d,d.mass] with t p i s q
  obtain ⟨u,r,l⟩ := p s
  have e := r (fun _ => 1) continuous_const
  rw [one,i] at e
  unfold target approxTarget atClock gap
  rw [proxy_value,e,←mul_sub,mul_comm (deriv τ t),←mul_assoc]
  exact ((slice_compare l.flow.local_loss h t q).scale (k _ s.1)).mul u.le

def tested (u₁ : Batch ps c C) (χ : ℝ → ℝ) (G : TestFn) (n : ℕ) (t : ℝ) :=
  let a := movingFrame u₁ first n t
  χ (trim t)*(∫ x,a.g x*(a.f x-G (tagged u₁ n (trim t,x)))^2 ∂clockVol)*weights ps n t

def approxTest (u₁ : Batch ps c C) (χ : ℝ → ℝ) (G : TestFn) (q : Probe) (n : ℕ) (t : ℝ) :=
  sample u₁ (proxy χ G q) n t*weights ps n t

theorem test_ct (u₁ : Batch ps c C) (a : Continuous χ) (h : Continuous G) (n) :
    Continuous (tested u₁ χ G n) := by
  have r : Continuous (fun z : ℝ × ℝ => G (tagged u₁ n (trim z.1,z.2))) :=
    h.comp ((tagged_ct u₁ n).comp ((trim_ct.comp continuous_fst).prodMk continuous_snd))
  have y : Continuous (fun z : ℝ × ℝ => (movingFrame u₁ first n z.1).g z.2*
      ((movingFrame u₁ first n z.1).f z.2-G (tagged u₁ n (trim z.1,z.2)))^2) :=
    (moving_g_ct u₁ first n).mul (((moving_f_ct u₁ first n).sub r).pow 2)
  have e := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) (f:=fun t x => (movingFrame u₁ first n t).g x*
      ((movingFrame u₁ first n t).f x-G (tagged u₁ n (trim t,x)))^2)
    y 0 1
  simp only [intervalIntegral.integral_of_le zero_le_one] at e
  exact ((a.comp trim_ct).mul e).mul (weights_ct ps n)

theorem finite_proxy (u₁ : Batch ps c C) (χ : ℝ → ℝ) (G : TestFn) (q : Probe) (n t) :
    sample u₁ (proxy χ G q) n t =
    χ (trim t)*(∫ x,(movingFrame u₁ first n t).g x*
      (q.read u₁ n t x-G (tagged u₁ n (trim t,x)))^2 ∂clockVol) := by
  rw [←integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [proxy,tagged,trim_eq (trim_mem t),response_normal]
  exact mul_left_comm _ _ _

theorem finite_compare (u₁ : Batch ps c C) (h : Continuous G)
    (k : ∀ t∈Icc (0:ℝ) 1,0≤χ t) (q : Probe) (n t) :
    Compare (tested u₁ χ G n t) (approxTest u₁ χ G q n t)
      (χ (trim t)*q.error u₁ n t) := by
  let a := movingFrame u₁ first n t
  have i : Continuous (fun x => G (tagged u₁ n (trim t,x))) :=
    h.comp ((tagged_ct u₁ n).comp (continuous_const.prodMk continuous_id))
  have j := q.read_ct u₁ n t
  unfold tested approxTest Probe.error
  dsimp only
  rw [finite_proxy,←mul_assoc]
  apply Compare.mul _ ((ps n).speed_bounds (trim t)).1
  apply Compare.scale _ (k _ (trim_mem t))
  apply Compare.integrate
  · exact ((a.cg.mul ((a.df.continuous.sub i).pow 2)).intervalIntegrable 0 1).1
  · exact ((a.cg.mul ((j.sub i).pow 2)).intervalIntegrable 0 1).1
  · exact ((a.cg.mul ((a.df.continuous.sub j).pow 2)).intervalIntegrable 0 1).1
  exact fun x => (Compare.pointwise _ _ _).scale (a.pg' x).le

end Marks

end Balance
end Material
end Recovery

end

/-! ## Control of the exact limit by the same truncated remainder -/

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

theorem gap_meas (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (q : Probe) :
    AEMeasurable (gap T τ m₁ Y₁ Y₂ q) clockVol := by
  let W := q.atLimit m₁ Y₁ Y₂
  have k (n : ℕ) : AEMeasurable (fun t => truncate n (W t)*deriv τ t) clockVol :=
    (q.passage v₁ (Nat.cast_nonneg n)).1.aemeasurable
  have r : AEMeasurable (fun t => deriv τ t*W t) clockVol := by
    apply aemeasurable_of_tendsto_metrizable_ae atTop k
    refine Eventually.of_forall fun x => ?_
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop |W x|)] with n j
    exact (mul_comm _ _).trans (congrArg (fun y => y*deriv τ x)
      (show W x=truncate n (W x) by
        rw [truncate,min_eq_right (abs_le.mp j).2,max_eq_right (abs_le.mp j).1]))
  exact v₁.total_limit.1.aemeasurable.sub r

theorem clamp_transfer {a b w K L δ : ℝ} (p : 0≤w) (v : 0≤K) (i : K≤L) (d : 0≤δ)
    (h : b-a*w≤b-truncate K a*w+δ) :
    truncate K a*w≤truncate L a*w+δ := by
  rcases le_total a L with k|k
  · have r : a≤truncate L a := by rw [truncate,min_eq_right k];exact le_max_right _ _
    linarith only [mul_le_mul_of_nonneg_right r p,h]
  have r : truncate K a≤truncate L a := by
    rw [truncate,truncate,min_eq_left (i.trans k),min_eq_left k]
    exact max_le ((neg_nonpos.mpr v).trans ((v.trans i).trans (le_max_right _ _)))
        (i.trans (le_max_right _ _))
  exact (mul_le_mul_of_nonneg_right r p).trans (le_add_of_nonneg_right d)

theorem margin_controls (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (q : Probe) (d : 0<δ) :
    ∃ A : ℝ,∀ K : ℝ,A≤K → 0≤K → ∀ᵐ t ∂clockVol,
      gap T τ m₁ Y₁ Y₂ q t≤q.margin T 1 K δ τ m₁ Y₁ Y₂ t := by
  obtain ⟨A,u⟩ := q.controlled u₁ d
  refine ⟨A,?_⟩
  intro K y k
  let a (B : ℝ) (n : ℕ) (t : ℝ) := truncate B (q.valueAt u₁ n t)*weights ps n t
  let b (B : ℝ) (t : ℝ) := truncate B (q.atLimit m₁ Y₁ Y₂ t)*deriv τ t
  have j (B n) : Integrable (a B n) clockVol := by
    have e : Continuous (q.valueAt u₁ n) :=
      workTest_ct u₁ q.hl.continuous q.hr.continuous continuous_const n
    exact ((((truncate_ct B).comp e).mul (weights_ct ps n)).intervalIntegrable 0 1).1
  have i (B) (r : 0≤B) : Integrable (b B) clockVol := (q.passage v₁ r).1
  have p (m : ℕ) : ∀ᵐ t ∂clockVol,b K t≤b (max K m) t+δ := by
    let L := max K (m:ℝ)
    have l : K≤L := le_max_left _ _
    have z := k.trans l
    apply compare_local (i K k) ((i L z).add (integrable_const δ))
    intro S s
    erw [integral_add (i L z).integrableOn (integrable_const _)]
    apply le_of_tendsto_of_tendsto ((q.passage v₁ k).2 S s)
      (((q.passage v₁ z).2 S s).add tendsto_const_nhds)
    refine Eventually.of_forall fun n => ?_
    change (∫ t in S,a K n t ∂clockVol)≤(∫ t in S,a L n t ∂clockVol)+(∫ _t in S,δ ∂clockVol)
    rw [←integral_add (j L n).integrableOn (integrable_const δ)]
    apply integral_mono (j K n).integrableOn ((j L n).integrableOn.add (integrable_const δ))
    intro t
    have f := u K y n t
    rw [q.expand,Probe.approx] at f
    exact clamp_transfer ((ps n).speed_bounds (trim t)).1 k l d.le f
  filter_upwards [ae_all_iff.mpr p] with t r
  let W := q.atLimit m₁ Y₁ Y₂ t
  obtain ⟨n,i⟩ := exists_nat_gt |W|
  have c : |W|≤max K n := le_max_of_le_right i.le
  have l : truncate (max K n) W=W := by
    rw [truncate,min_eq_right (abs_le.mp c).2,max_eq_right (abs_le.mp c).1]
  have e : truncate K W*deriv τ t ≤ truncate (max K n) W*deriv τ t+δ := r n
  rw [l] at e
  change rateLoss T m₁ τ t-deriv τ t*W ≤ 1*(rateLoss T m₁ τ t-truncate K W*deriv τ t+δ)
  linarith only [e]

end Marks

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Marks.target_compare
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Marks.finite_compare
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Marks.gap_meas
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Marks.margin_controls
