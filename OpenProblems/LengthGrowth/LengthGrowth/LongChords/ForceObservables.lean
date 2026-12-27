import LengthGrowth.LongChords.PeriodicTests

/-! # Compact marks and absolute force bounds -/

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

open Oscillation.Rotor.Moments Testing Geometry
namespace ForceTest
variable {p₀ : Flow T K M} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
  {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {u₁ : Batch ps c C}
  {B : ℝ}

abbrev Mark := ℝ × ℝ × ℂ

def axis (z : Mark) := z.2.2
def side (z : Mark) := I*z.2.2
def forceVector (z : Mark) := (z.1^2/2) • axis z + z.2.1 • side z

def box (c M : ℝ) :=
  {z : Mark | |z.1|≤bound c M ∧ |z.2.1|≤bound c M ∧ ‖axis z‖=1 ∧
    ‖forceVector z‖∈Icc c M}

theorem force_ct : Continuous forceVector := by unfold forceVector axis side;fun_prop
theorem compact (c M : ℝ) : IsCompact (box c M) := by
  have k := (isCompact_Icc (a:=-bound c M) (b:=bound c M)).prod
    ((isCompact_Icc (a:=-bound c M) (b:=bound c M)).prod
      (isCompact_sphere (0:ℂ) 1))
  have r := k.inter_right ((isClosed_Icc (a:=c) (b:=M)).preimage force_ct.norm)
  convert! r using 1
  ext z
  simp only [box,mem_ofPred_eq,mem_inter_iff,mem_prod,mem_Icc,mem_preimage,
    Metric.mem_sphere,dist_zero_right,axis,abs_le,and_assoc]

def mark (p₀ : Flow T K M) (t x : ℝ) : Mark :=
  ((dataAt p₀ t).u x,(dataAt p₀ t).p x,tangent (curveAt p₀ t).position x)

theorem physical (p₀ : Flow T K M) (t x) :
    forceVector (mark p₀ t x)=(1/K^2) • stress (curveAt p₀ t).position x := by
  simp only [forceVector,axis,side,mark,dataAt,Geometry.sample,stress,normal,
    Complex.real_smul]
  push_cast
  ring

theorem mark_mem (v : Annular p₀ c) (r : Ready K c M) (i : t∈Icc 0 T) (x) :
    mark p₀ t x∈box c M := by
  have j := v.bounds r i
  refine ⟨j.height _,j.momentum _,tangent_unit (curveAt p₀ t).regular _,?_⟩
  have f := v.interval i x
  rw [dataAt,Geometry.radius] at f
  rw [physical,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    one_div,inv_mul_eq_div]
  exact f

variable (a₁ : SmoothStart p₀)

include a₁ in
theorem mark_ct : Continuous (Function.uncurry (mark p₀)) :=
  (Cubic.joint a₁ first).cu.prodMk ((Cubic.joint a₁ first).cp.prodMk
    (a₁.continuous tangent (fun d => d.tangent_joint_smooth.continuousOn)))

end ForceTest
end Label
end Material
end Recovery

end

/-! ## Integrated force cost with one factor of clock speed -/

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

open Oscillation.Rotor.Moments Testing Geometry
namespace ForceTest
variable {p₀ : Flow T K M} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
  {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {u₁ : Batch ps c C}
  {B : ℝ}

theorem force_L1 (z : Sample P ε) :
    |prim (fun x => z.ρ x*|z.f x|) P|^2 ≤ z.len*z.diss := by
  have t := z.period
  have p : 0<z.len :=
    by
      have i := z.period
      simpa [Sample.len,prim] using (strictMono_of_hasDerivAt_pos (prime z.cr) z.speed i)
  have e : avg P z.ρ 0≤z.len/P := by simp [avg,Sample.len,prim]
  have f : Continuous (fun x => z.ρ x*|z.f x|) := z.cr.mul z.df.continuous.abs
  have g : Continuous (fun x => z.ρ x*z.f x^2) := z.cr.mul (z.df.continuous.pow _)
  have d := avg_square t (div_pos p t) f z.cr g (fun x => (z.speed x).le)
    (fun x => mul_nonneg (z.speed x).le (sq_nonneg _))
    (fun x => by rw [mul_pow,sq_abs];exact le_of_eq (by ring)) e
  simp only [avg,zero_add] at d
  field_simp at d
  rw [sq_abs]
  exact d

def value (p₀ : Flow T K M) (s : ℝ) (f : ℝ → ℝ) :=
  let z := dataAt p₀ (p₀.phys s)
  p₀.alpha s*prim (fun x => z.ρ x*z.f x*f x) p₀.shape.period

def amp (T M : ℝ) := √(M*(T+M^2))

theorem mass_cap (p₀ : Flow T K M) (i : s∈Icc 0 1) :
    let z := dataAt p₀ (p₀.phys s)
    p₀.alpha s * prim (fun x => z.ρ x*|z.f x|) p₀.shape.period≤
      √(p₀.alpha s)*amp T M := by
  let z := dataAt p₀ (p₀.phys s)
  have j := p₀.within i
  have p := (p₀.speed_bounds s).1
  have h := p₀.zoom
  have e := p₀.bd
  have b : z.len≤M := by rw [show z.len=_ from len p₀ j.1];exact (div_le_iff₀ h).mpr (p₀.length _ j)
  have a : p₀.alpha s*z.diss≤T+M^2 := by
    rw [show z.diss=_ from cost p₀ j.1]
    have g := p₀.pos_loss (p₀.phys s)
    apply le_trans _ p₀.span_up
    rw [Flow.alpha,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [p₀.span_pos]
  have l := force_L1 z
  rw [sq_abs] at l
  have q := p₀.duration
  dsimp only
  apply le_of_sq_le_sq _ (by unfold amp;positivity)
  rw [mul_pow,mul_pow,amp,Real.sq_sqrt p,Real.sq_sqrt (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left l (sq_nonneg (p₀.alpha s)))
  have v : 0≤z.diss := by rw [show z.diss=_ from cost p₀ j.1];exact p₀.pos_loss _
  calc
    _ = p₀.alpha s*(z.len*(p₀.alpha s*z.diss)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul b a (mul_nonneg p v) e.le) p

end ForceTest
end Label
end Material
end Recovery

end

/-! ## Norm estimate for the material functional -/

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

open Oscillation.Rotor.Moments Testing Geometry
namespace ForceTest
variable {p₀ : Flow T K M} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
  {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {u₁ : Batch ps c C}
  {B : ℝ}

variable (p₀ : Flow T K M)

theorem value_cap (i : s∈Icc 0 1) (b : 0≤B) (a : Continuous f) (h : ∀ x,|f x|≤B) :
    |value p₀ s f|≤√(p₀.alpha s)*amp T M*B := by
  let z := dataAt p₀ (p₀.phys s)
  have q := (p₀.speed_bounds s).1
  have c : Continuous (fun x => z.ρ x*z.f x*f x) := (z.cr.mul z.df.continuous).mul a
  have d : Continuous (fun x => z.ρ x*|z.f x| * B) :=
    (z.cr.mul z.df.continuous.abs).mul continuous_const
  have l : |prim (fun x => z.ρ x*z.f x*f x) p₀.shape.period|≤
      prim (fun x => z.ρ x*|z.f x|) p₀.shape.period*B := by
    apply (intervalIntegral.abs_integral_le_integral_abs p₀.shape.period_pos.le).trans
    rw [prim,←intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_mono_on p₀.shape.period_pos.le
      (c.abs.intervalIntegrable _ _) (d.intervalIntegrable _ _)
    intro x _
    simp only [abs_mul,abs_of_pos (z.speed x)]
    exact mul_le_mul_of_nonneg_left (h x) (mul_nonneg (z.speed x).le (abs_nonneg _))
  simp only [value,abs_mul,abs_of_nonneg q]
  apply (mul_le_mul_of_nonneg_left l q).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mass_cap p₀ i) b

theorem value_sub (s) (a : Continuous f) (b : Continuous g) :
    value p₀ s f-value p₀ s g=value p₀ s (fun x => f x-g x) := by
  let z := dataAt p₀ (p₀.phys s)
  have h (f₀ : ℝ → ℝ) (r : Continuous f₀) :
      Continuous (fun x => z.ρ x*z.f x*f₀ x) := (z.cr.mul z.df.continuous).mul r
  simp only [value,prim,mul_sub]
  rw [intervalIntegral.integral_sub (f:=fun x => z.ρ x*z.f x*f x)
    (g:=fun x => z.ρ x*z.f x*g x) ((h f a).intervalIntegrable _ _) ((h g b).intervalIntegrable _ _)]
  ring

end ForceTest
end Label
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.compact
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.physical
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.mark_mem
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.mark_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.force_L1
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.mass_cap
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.value_cap
#print axioms LengthGrowth.LongChords.Recovery.Material.Label.ForceTest.value_sub
