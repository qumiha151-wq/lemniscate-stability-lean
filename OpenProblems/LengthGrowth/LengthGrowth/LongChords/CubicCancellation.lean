import LengthGrowth.LongChords.CubicRectangle

/-! # Uniform decay of the cubic primitive on the common clock -/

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

namespace Label
variable {P ξ : ℝ}

open Frenet
variable {P ξ : ℝ}

open Oscillation.Rotor.Moments
namespace Cubic
variable {ρ p r r' φ φ' φ'' u f a m h h' h'' ε q : ℝ}

variable {B : ℝ}

open Geometry
variable {p₀ : Flow T K M} (a₁ : SmoothStart p₀) (l₀ : Projection) (k₀ : Jet) (w : Test)

variable (j₁ : Annular p₀ c) (h₁ : Ready K c M)
  (cp₁ : price c (bound c M)≤C) (pc : 1≤C) (bb₁ : 1≤B) (ctr₁ : Controlled k₀ w (bound c M) B)
include j₁ h₁ cp₁ pc bb₁ ctr₁

def factor (K₁ B C : ℝ) := B*(2+K₁*(1+C))

theorem correction_bound (i : t∈Icc 0 T) :
    |prim (correction a₁ l₀ k₀ w) t|≤factor (bound c M) B C*(T+M^2) := by
  let H := factor (bound c M) B C
  have v : 1≤bound c M := (j₁.bounds h₁ i).large
  have r : 0≤H := by unfold H factor;positivity
  have y := (rates a₁ l₀ k₀ w).2
  have u : IntervalIntegrable p₀.loss volume 0 t :=
    (p₀.cl.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc i.1
  have g : IntervalIntegrable (fun s => H*(1+p₀.loss s)) volume 0 t :=
    (intervalIntegrable_const.add u).const_mul _
  apply (intervalIntegral.abs_integral_le_integral_abs i.1).trans
  apply (intervalIntegral.integral_mono_on i.1 (y.abs.intervalIntegrable _ _) g _).trans
  · rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const u,intervalIntegral.integral_const,
      sub_zero,smul_eq_mul,mul_one]
    apply mul_le_mul_of_nonneg_left _ r
    linarith only [i.2,p₀.total i,p₀.positive t,p₀.bounded (left_mem_Icc.mpr p₀.duration.le)]
  · intro s m
    have a := j₁.bounds h₁ (show s∈Icc 0 T from ⟨m.1,m.2.trans i.2⟩)
    have z := Row.residual_size (z:=row a₁ l₀ s) a cp₁ pc bb₁ ctr₁
    change |correction a₁ l₀ k₀ w s|≤H*(1+(dataAt p₀ s).diss) at z
    rwa [cost _ m.1] at z

def budget (T M c B C : ℝ) :=
  2*B*bound c M+factor (bound c M) B C*(T+M^2)

theorem cost_bound (i : t∈Icc 0 T) :
    |prim (integral a₁ l₀ k₀ w) t|≤scale K*budget T M c B C := by
  have h (r : ℝ) (m : r∈Icc 0 T) :
      |cubic a₁ l₀ k₀ w r|≤scale K*B*bound c M :=
    Row.primitive_size (z:=row a₁ l₀ r) (j₁.bounds h₁ m) bb₁ ctr₁
  have f := correction_bound a₁ l₀ k₀ w j₁ h₁ cp₁ pc bb₁ ctr₁ i
  have s : 0≤scale K := by unfold scale;positivity
  rw [primitive a₁ l₀ k₀ w i.1]
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_sub _ _) le_rfl).trans
  rw [abs_mul,abs_of_nonneg s]
  unfold budget
  linarith only [h t i,h 0 (left_mem_Icc.mpr p₀.duration.le),mul_le_mul_of_nonneg_left f s]

end Cubic
end Label
end Material
end Recovery

end

/-! ## Vanishing of every cubic angular test on the loss clock -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Label
variable {P ξ : ℝ}

open Frenet
variable {P ξ : ℝ}

open Oscillation.Rotor.Moments
namespace Cubic
variable {ρ p r r' φ φ' φ'' u f a m h h' h'' ε q : ℝ}

variable {B : ℝ}

open Geometry
variable {p₀ : Flow T K M} (a₁ : SmoothStart p₀) (l₀ : Projection) (k₀ : Jet) (w : Test)

theorem clock_primitive (p₀ : Flow T K M) {g : ℝ → ℝ} (a : Continuous g) (i : s∈Icc 0 1) :
    prim (fun x => p₀.alpha x*g (p₀.phys x)) s=prim g (p₀.phys s) := by
  have h := p₀.lipschitz.1.continuousOn.mono (Icc_subset_Icc_right i.2)
  have u : Continuous (prim g) := continuous_iff_continuousAt.mpr fun x => (prime a x).continuousAt
  have v : ContinuousOn (fun x => p₀.alpha x*g (p₀.phys x)) (Icc 0 s) :=
    (p₀.alpha_ct.mono (Icc_subset_Icc_right i.2)).mul (a.comp_continuousOn h)
  have d (t) (l : t∈Ioo 0 s) : HasDerivAt (fun x => prim g (p₀.phys x))
      (p₀.alpha t*g (p₀.phys t)) t := by
    rw [mul_comm]
    exact (prime a _).comp t (p₀.derivative ⟨l.1,l.2.trans_le i.2⟩)
  have j := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le i.1
    (u.comp_continuousOn h) d (v.intervalIntegrable_of_Icc i.1)
  simpa only [p₀.initial,Function.comp_apply,prim,intervalIntegral.integral_same,sub_zero] using j

variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} (u₁ : Batch ps c C)

def signal (n : ℕ) (s : ℝ) :=
  (ps n).alpha s*integral (u₁.smooth n) l₀ k₀ w ((ps n).phys s)

theorem cancel : TendstoUniformlyOn (fun n => prim (signal l₀ k₀ w u₁ n)) (fun _ => 0)
    atTop (Icc 0 1) := by
  obtain ⟨B,b,d⟩ := control k₀ w (bound c M)
  have e : Tendsto (fun n => scale (k₁ n)*budget T M c B C) atTop (𝓝 0) := by
    simpa only [zero_mul] using u₁.little.mul_const (budget T M c B C)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε i
  filter_upwards [e.eventually (gt_mem_nhds i)] with n j
  intro x h
  rw [Real.dist_eq,zero_sub,abs_neg]
  change |prim (fun x => (ps n).alpha x*integral (u₁.smooth n) l₀ k₀ w ((ps n).phys x)) x|<ε
  rw [
    clock_primitive (ps n) (rates (u₁.smooth n) l₀ k₀ w).1 h]
  exact lt_of_le_of_lt (cost_bound (u₁.smooth n) l₀ k₀ w (u₁.annulus n)
    (u₁.small n) u₁.enough u₁.rotor.basic b d ((ps n).within h)) j

end Cubic
end Label
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Cubic.correction_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Cubic.cost_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Cubic.clock_primitive
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.Cubic.cancel
