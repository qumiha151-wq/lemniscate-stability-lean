import LengthGrowth.LongChords.NormalCovariance

/-! # Dual lower bound for the material force square -/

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
namespace Frenet
variable {K : ℝ}

open Average Oscillation.Rotor Oscillation.Rotor.Modes
variable {e₁ m₁ : ℕ → ℝ} {W₁ W₂ : ℝ → ℝ} {w z₀ : ∀ n,Axis c K (e₁ n) (m₁ n)}

variable {R₀ : ℝ → ℝ} {A₁ A₂ : ℕ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ}

def functional (W h : ℝ → ℝ) :=
  h 1*W 1 - h 0*W 0 - pair (deriv h) W

theorem Axis.parts (a : Axis c K ε m) (b : ContDiff ℝ 1 f) :
    pair f (fun x => a.g x*a.f x*a.N x) = functional a.raw f := by
  have v : Continuous (fun x => a.g x*a.f x*a.N x) :=
    (a.cg.mul a.df.continuous).mul a.cn
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    b.continuous.continuousOn a.raw_cont.continuousOn
    (fun x _ => (b.differentiable (by decide) x).hasDerivAt)
    (fun x _ => a.raw_deriv x) ((b.continuous_deriv le_rfl).intervalIntegrable _ _)
    (v.intervalIntegrable _ _)

theorem derivative_limit (p : Slow (fun n => (w n).raw) W₁)
    (a : ContDiff ℝ 1 f) :
    Tendsto (fun n => pair f (fun x => (w n).g x*(w n).f x*(w n).N x))
      atTop (𝓝 (functional W₁ f)) := by
  simp only [Axis.parts _ a,functional]
  exact (((p.uniform.tendsto_at (right_mem_Icc.mpr zero_le_one)).const_mul _).sub
    ((p.uniform.tendsto_at (left_mem_Icc.mpr zero_le_one)).const_mul _)).sub
    (p.law.test (fixed (a.continuous_deriv le_rfl)))

def normalTest (a b : Axis c K ε m) (f g : ℝ → ℝ) (x) := f x*a.N x+g x*b.N x
theorem normal_ct (a b : Axis c K ε m) (d : Continuous f) (j : Continuous g) :
    Continuous (normalTest a b f g) := (d.mul a.cn).add (j.mul b.cn)

theorem Paired.linear (p : Paired w z₀ m R₀ W₁ W₂)
    (a : ContDiff ℝ 1 f) (b : ContDiff ℝ 1 g) (j : ContDiff ℝ 1 q) :
    Tendsto (fun n => pair q (fun x => (w n).g x*(w n).f x*normalTest (w n) (z₀ n) f g x))
      atTop (𝓝 (functional W₁ (fun x => q x*f x)+functional W₂ (fun x => q x*g x))) := by
  have i := derivative_limit p.one (j.mul a)
  have r := derivative_limit p.two (j.mul b)
  refine (i.add r).congr' (Eventually.of_forall fun n => ?_)
  let y := w n
  let z := z₀ n
  have u := ((j.continuous.mul a.continuous).mul ((y.cg.mul y.df.continuous).mul y.cn))
  have v := ((j.continuous.mul b.continuous).mul ((z.cg.mul z.df.continuous).mul z.cn))
  unfold pair
  rw [←intervalIntegral.integral_add
    (f:=fun x => q x*f x*((w n).g x*(w n).f x*(w n).N x))
    (g:=fun x => q x*g x*((z₀ n).g x*(z₀ n).f x*(z₀ n).N x))
    (u.intervalIntegrable _ _) (v.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [p.g,p.f,normalTest]
  ring
end Frenet
end Recovery

end

/-! ## Local dual formula for the force square -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Frenet
variable {K : ℝ}

open Average Oscillation.Rotor Oscillation.Rotor.Modes
variable {e₁ m₁ : ℕ → ℝ} {W₁ W₂ : ℝ → ℝ} {w z₀ : ∀ n,Axis c K (e₁ n) (m₁ n)}

variable {R₀ : ℝ → ℝ} {A₁ A₂ : ℕ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ}

def dualValue (m : ℝ) (R₀ W₁ W₂ f g q : ℝ → ℝ) :=
  2*(functional W₁ (fun x => q x*f x)+functional W₂ (fun x => q x*g x))
    - pair q (normalForm m R₀ W₁ W₂ f g)

def dualTest (a b : Axis c K ε m) (f g q : ℝ → ℝ) :=
  2*pair q (fun x => a.g x*a.f x*normalTest a b f g x) -
    pair q (fun x => a.g x*normalTest a b f g x^2)

theorem Paired.dual (p : Paired w z₀ m R₀ W₁ W₂)
    (a : ContDiff ℝ 1 f) (b : ContDiff ℝ 1 g) (j : ContDiff ℝ 1 q) :
    Tendsto (fun n => dualTest (w n) (z₀ n) f g q)
      atTop (𝓝 (dualValue m R₀ W₁ W₂ f g q)) :=
  ((p.linear a b j).const_mul 2).sub
    ((p.normal (fixed a.continuous) (fixed b.continuous)).test (fixed j.continuous))

theorem dual_bound (v u : Axis c K ε m)
    (a : Continuous f) (b : Continuous g) (j : Continuous q)
    (l : ∀ x∈Icc 0 1,0≤q x) :
    dualTest v u f g q ≤ pair q (fun x => v.g x*v.f x^2) := by
  let r := normalTest v u f g
  have h := normal_ct v u a b
  have i := j.mul ((v.cg.mul v.df.continuous).mul h)
  have d := j.mul (v.cg.mul (h.pow 2))
  have k := j.mul (v.cg.mul (v.df.continuous.pow 2))
  unfold dualTest pair
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_sub
    (f:=fun x => 2*(q x*(v.g x*v.f x*r x)))
    (g:=fun x => q x*(v.g x*r x^2))
    ((continuous_const.mul i).intervalIntegrable _ _) (d.intervalIntegrable _ _)]
  apply intervalIntegral.integral_mono_on zero_le_one
    (((continuous_const.mul i).sub d).intervalIntegrable _ _) (k.intervalIntegrable _ _)
  intro x hx
  change 2*(q x*(v.g x*v.f x*r x))-q x*(v.g x*r x^2) ≤ q x*(v.g x*v.f x^2)
  linarith only [mul_nonneg (mul_nonneg (l x hx) (v.pg' x).le) (sq_nonneg (v.f x-r x))]
end Frenet
end Recovery

end

/-! ## Building the weighted pair from the stress limits -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Frenet
variable {K : ℝ}

open Average Oscillation.Rotor Oscillation.Rotor.Modes
variable {e₁ m₁ : ℕ → ℝ} {W₁ W₂ : ℝ → ℝ} {w z₀ : ∀ n,Axis c K (e₁ n) (m₁ n)}

variable {R₀ : ℝ → ℝ} {A₁ A₂ : ℕ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ}

open Material
def magnitude (W₁ W₂ : ℝ → ℝ) (x) := √(√(W₁ x^2+W₂ x^2))
def clipped (W₁ : ℝ → ℝ) (x) := W₁ (trim x)
theorem restrict (u : TendstoUniformlyOn A₁ W₁ atTop (Icc 0 1))
    (k : ∀ n, Continuous (A₁ n)) :
    Slow A₁ (clipped W₁) := by
  have c : ContinuousOn W₁ (Icc 0 1) :=
    u.continuousOn (Eventually.of_forall fun n => (k n).continuousOn).frequently
  refine ⟨k,c.comp_continuous trim_ct trim_mem,?_⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ i
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp u _ i] with n h x j
  rw [clipped,trim_eq j]
  exact h x j

theorem Axis.Aligned.root {a b : Axis c K ε m} (p : a.Aligned b) :
    a.root=magnitude a.raw b.raw := by
  funext x
  unfold Axis.root magnitude
  rw [←p.square x]
  rfl

theorem make_pair
    (o : Bounds C) (k : 1/√c≤C) (hi : Tendsto e₁ atTop (𝓝 0))
    (h : Tendsto m₁ atTop (𝓝 m)) (d : ∀ n,(w n).cost≤D)
    (a : ∀ n,(w n).Aligned (z₀ n)) (b : ∀ n,(z₀ n).g=(w n).g) (l : ∀ n,(z₀ n).f=(w n).f)
    (i : TendstoUniformlyOn (fun n => (w n).raw) W₁ atTop (Icc 0 1))
    (j : TendstoUniformlyOn (fun n => (z₀ n).raw) W₂ atTop (Icc 0 1)) :
    Paired w z₀ m (magnitude (clipped W₁) (clipped W₂)) (clipped W₁) (clipped W₂) := by
  have p := restrict i (fun n => (w n).raw_cont)
  have q := restrict j (fun n => (z₀ n).raw_cont)
  have r : Slow (fun n => (w n).root) (magnitude (clipped W₁) (clipped W₂)) := by
    simp only [(a _).root]
    exact ((p.pow 2).add (q.pow 2)).sqrt.sqrt
  refine ⟨⟨h,r,?_,hi,mode_law w o k hi d⟩,a,b,l,p,q⟩
  intro x
  have e := (w 0).threshold
  have v := r.uniform.tendsto_at (trim_mem x)
  have y : √c≤magnitude (clipped W₁) (clipped W₂) (trim x) :=
    ge_of_tendsto' v (fun n => Real.sqrt_le_sqrt ((w n).positive _))
  simp only [magnitude,clipped,trim_eq (trim_mem x)] at y
  exact (Real.sqrt_pos.mpr e).trans_le y
end Frenet
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.parts
#print axioms LengthGrowth.LongChords.Recovery.Frenet.derivative_limit
#print axioms LengthGrowth.LongChords.Recovery.Frenet.normal_ct
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Paired.linear
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Paired.dual
#print axioms LengthGrowth.LongChords.Recovery.Frenet.dual_bound
#print axioms LengthGrowth.LongChords.Recovery.Frenet.restrict
#print axioms LengthGrowth.LongChords.Recovery.Frenet.Axis.Aligned.root
#print axioms LengthGrowth.LongChords.Recovery.Frenet.make_pair
