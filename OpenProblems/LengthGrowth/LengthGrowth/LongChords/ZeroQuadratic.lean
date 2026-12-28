import LengthGrowth.LongChords.ZeroDual

/-! # The weighted quadratic lower bound -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace LengthGrowth.LongChords.Recovery.Material.Zero

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open Oscillation Oscillation.Rotor
variable {H : ℝ → ℝ → ℝ} {B : ℝ}
variable {ρ M₀ : ℕ → ℝ} {w : ∀ n,Axis K (ρ n) (M₀ n)}
variable {X₀ X₁ W₀ W₁ S₀ : ℕ → ℝ → ℝ} {f g l v₀ q u₁ : ℝ → ℝ}

open Average
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {z₀ : ∀ n,Axis K (ρ n) (M₀ n)}

variable {G : ℝ → ℝ} {j : ℕ → ℕ}

open Dissipation.Gradient

def cost (m : ℝ) (P₁ P₂ : ℝ → ℝ) := squareCost m (amplitude P₁ P₂) P₁ P₂

theorem amp_unit (p : 0<N (P₁ x) (P₂ x)) :
    (P₁ x/amplitude P₁ P₂ x^2)^2+(P₂ x/amplitude P₁ P₂ x^2)^2=1 := by
  have e := amp_pos p
  have j : (amplitude P₁ P₂ x^2)^2=P₁ x^2+P₂ x^2 := by
    rw [amplitude,Real.sq_sqrt (show 0≤rad P₁ P₂ x from Real.sqrt_nonneg _)]
    exact Real.sq_sqrt p.le
  rw [div_pow,div_pow,←add_div,←j,div_self (by positivity)]

theorem amp_density (p : 0<N (P₁ x) (P₂ x)) (t : 0<m) :
    0<density m (amplitude P₁ P₂) x :=
  div_pos t (mul_pos cycle.mean_pos (sq_pos_of_pos (amp_pos p)))

theorem tensor_eq (p : 0<N (P₁ x) (P₂ x)) (m u v : ℝ) :
    tensor m u v P₁ P₂ x =
    let a := P₁ x/amplitude P₁ P₂ x^2
    let b := P₂ x/amplitude P₁ P₂ x^2
    density m (amplitude P₁ P₂) x/3*(2*(u*a+v*b)^2+(v*a-u*b)^2) := by
  have j := amp_pos p
  have i := cycle.mean_pos
  dsimp only [tensor,quadratic,density]
  field_simp

theorem optimal (p : 0<N (P₁ x) (P₂ x)) (t : 0<m) (a : 0≤k)
    (u : ∀ f g : ℝ,k*(2*(f*deriv P₁ x+g*deriv P₂ x)-tensor m f g P₁ P₂ x)≤B) :
    k*cost m P₁ P₂ x≤B := by
  let f := opt1 m (amplitude P₁ P₂) P₁ P₂ x
  let g := opt2 m (amplitude P₁ P₂) P₁ P₂ x
  refine le_trans (mul_le_mul_of_nonneg_left ?_ a) (u f g)
  rw [tensor_eq p]
  have h := diagonal_bound (u:=deriv P₁ x) (v:=deriv P₂ x)
    (f:=f) (g:=g) (amp_density p t) (amp_unit p)
  dsimp only [cost,squareCost,f,g,opt1,opt2,parallelPart,transversePart] at h ⊢
  simpa only [sub_self,zero_pow (by decide : 2≠0),add_zero,mul_zero] using h

end

/-! ## Pointwise dissipation on the differentiability set -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open Oscillation Oscillation.Rotor
variable {H : ℝ → ℝ → ℝ} {B : ℝ}
variable {ρ M₀ : ℕ → ℝ} {w : ∀ n,Axis K (ρ n) (M₀ n)}
variable {X₀ X₁ W₀ W₁ S₀ : ℕ → ℝ → ℝ} {f g l v₀ q u₁ : ℝ → ℝ}

open Average
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {z₀ : ∀ n,Axis K (ρ n) (M₀ n)}

variable {G : ℝ → ℝ} {j : ℕ → ℕ}

open Dissipation.Gradient

theorem slice_open : ∀ᵐ x ∂sliceVol,x∈Ioo (0:ℝ) 1 := by
  rw [sliceVol,←Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact ae_restrict_mem measurableSet_Ioo

theorem cost_nn (t : 0<m) (P₁ P₂ : ℝ → ℝ) (x) : 0≤cost m P₁ P₂ x := by
  have p := cycle.mean_pos
  dsimp only [cost,squareCost,density]
  positivity

theorem measurable_cost (m) (a : Continuous P₁) (b : Continuous P₂) :
    Measurable (cost m P₁ P₂) := by
  have e := a.measurable
  have f := b.measurable
  unfold cost squareCost density parallelPart transversePart amplitude Planar.rad Phase.Time.radius
  dsimp only
  fun_prop

structure LowerWeight (X₀ : ℕ → ℝ → ℝ) (P₁ P₂ q : ℝ → ℝ) : Prop where
  ct : ∀ n,Continuous (X₀ n)
  nn : ∀ n x,0≤X₀ n x
  law : AEStronglyMeasurable q sliceVol
  positive : ∀ᵐ x ∂sliceVol,0≤q x
  lower : ∀ᵐ x ∂sliceVol,0<N (P₁ x) (P₂ x) → ∀ k : ℝ,0<k → k<q x → Below X₀ x k

theorem Joined.derivative (e : Joined w z₀ m P₁ P₂)
    (d₀ : Distribution (fun n => charged (w n) (X₀ n)) G j)
    (y : Regular m F₁ F₂ P₁ P₂)
    (w₀ : Integrable (fun x => (rad P₁ P₂ x)⁻¹) sliceVol)
    (c₁ : LowerWeight X₀ P₁ P₂ q) :
    ∀ᵐ x ∂sliceVol,q x*cost m P₁ P₂ x≤deriv G x := by
  obtain ⟨p,r⟩ := e.ac y.mass w₀
  filter_upwards [slice_open,c₁.positive,y.nz,c₁.lower,
    ae_restrict_of_ae p.ae_differentiableAt,ae_restrict_of_ae r.ae_differentiableAt,
    ae_restrict_of_ae d₀.mono.ae_differentiableAt] with x i l b z s t j
  have v : x∈uIcc (0:ℝ) 1 := by rw [uIcc_of_le zero_le_one];exact Ioo_subset_Icc_self i
  rcases l.eq_or_lt with f|f
  · rw [←f,zero_mul];exact d₀.mono.deriv_nonneg
  have u : Continuous fun k : ℝ => k*cost m P₁ P₂ x := continuous_id.mul continuous_const
  apply le_of_tendsto (u.continuousWithinAt (x:=q x) (s:=Iio (q x)))
  filter_upwards [Ioo_mem_nhdsLT f] with k g
  exact optimal b y.mass g.1.le
    (e.point d₀ c₁.ct i b (s v) (t v) j g.1.le (z b k g.1 g.2))

end

/-! ## Integrated weighted square bound -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open Oscillation Oscillation.Rotor
variable {H : ℝ → ℝ → ℝ} {B : ℝ}
variable {ρ M₀ : ℕ → ℝ} {w : ∀ n,Axis K (ρ n) (M₀ n)}
variable {X₀ X₁ W₀ W₁ S₀ : ℕ → ℝ → ℝ} {f g l v₀ q u₁ : ℝ → ℝ}

open Average
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {z₀ : ∀ n,Axis K (ρ n) (M₀ n)}

variable {G : ℝ → ℝ} {j : ℕ → ℕ}

open Dissipation.Gradient

theorem Joined.weighted_square (e : Joined w z₀ m P₁ P₂)
    (y : Regular m F₁ F₂ P₁ P₂)
    (w₀ : Integrable (fun x => (rad P₁ P₂ x)⁻¹) sliceVol)
    (c₁ : LowerWeight X₀ P₁ P₂ q)
    (b : ∀ n,total (charged (w n) (X₀ n))≤B) :
    Integrable (fun x => q x*cost m P₁ P₂ x) sliceVol ∧
    total (fun x => q x*cost m P₁ P₂ x)≤B := by
  obtain ⟨j,G,d⟩ := extract_distribution (X₀:=fun n => charged (w n) (X₀ n))
    (fun n => (c₁.ct n).mul (w n).continuous_cost)
    (fun n x => mul_nonneg (c₁.nn n x) (burn_nn (w n) x)) b
  have r := e.derivative d y w₀ c₁
  have h := d.mono.monotoneOn (uIcc 0 1)
  have g : Integrable (deriv G) sliceVol := h.intervalIntegrable_deriv.1
  have v : Integrable (fun x => q x*cost m P₁ P₂ x) sliceVol :=
    integrable_of_le_of_le (c₁.law.mul (measurable_cost m y.cx y.cy).aestronglyMeasurable)
      (c₁.positive.mono fun x k => mul_nonneg k (cost_nn y.mass _ _ x)) r (integrable_const 0) g
  have i := h.intervalIntegral_deriv_mem_uIcc
  rw [uIcc_of_le (sub_nonneg.mpr (d.mono zero_le_one)),intervalIntegral.integral_of_le zero_le_one] at i
  refine ⟨v,?_⟩
  rw [total,intervalIntegral.integral_of_le zero_le_one]
  exact (integral_mono_ae v g r).trans (i.2.trans (d.top b))

theorem LowerWeight.sub (h : LowerWeight X₀ P₁ P₂ q) (a : Tendsto j atTop atTop) :
    LowerWeight (fun n => X₀ (j n)) P₁ P₂ q := by
  refine ⟨fun n => h.ct _,fun n => h.nn _,h.law,h.positive,?_⟩
  exact h.lower.mono fun x v p k l t => (v p k l t).mono fun y m => a.eventually m

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.optimal
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.tensor_eq
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Joined.derivative
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.measurable_cost
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Joined.weighted_square
