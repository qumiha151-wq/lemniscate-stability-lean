import LengthGrowth.LongChords.SpatialCosts

/-! # Transporting the limiting stress on positive speed slices -/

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

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

variable {δ U₀ : ℝ}

variable {I₀ : Set ℝ}

variable {r₀ a₀ b₀ L₀ : ℝ} {N₁ J₁ : ℝ → ℝ → ℝ}

variable {r₁ : ℝ → ℝ}

variable {E₁ : ℕ → ℝ → ℝ}

variable {W : ℝ → (ℝ → ℝ) → ℝ}

variable {A₀ n₀ H₀ : ℝ → ℝ} {A₃ : ℝ → ℝ → ℝ}

variable {A₄ n₄ X₄ : ℝ → ℝ} {d₁ d₂ : ℝ}

variable {v₀ : ℕ → ℝ}

variable {d₃ : ℝ} {W₀ : ℝ → (ℝ → ℝ) → ℝ}

variable {R₃ Z₃ A₅ : ℝ → ℝ}

variable {H₁ H₂ : ℝ}

variable {z₀ : Phase.Slice P}

def jacLower (K : ℝ) := (1/K)/√(2*K)
def rootLower (K : ℝ) := √(1/K)

theorem jac_pos (h : 0<K) : 0<jacLower K := by unfold jacLower;positivity
theorem root_pos (h : 0<K) : 0<rootLower K := by unfold rootLower;positivity

structure Layer (C K m α P D B : ℝ) (R₀ W₁ W₂ X V A₀ n₀ : ℝ → ℝ) (L₁ : Field → ℝ) : Prop where
  flow : Moving C K m α R₀ W₁ W₂ X V L₁
  chart : RegularGauge P D (jacLower K) A₀ n₀
  loss : Positive B L₁
  density : ∀ x∈Icc (0:ℝ) 1,n₀ x=m/R₀ x
  seam : W₁ 0=W₁ 1 ∧ W₂ 0=W₂ 1 ∧ R₀ 0=R₀ 1

theorem layer_ae (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν) :
    ∀ᵐ t ∂clockVol,t∈inside T τ → 0<deriv τ t →
      Layer C (bound c M) (m₁ t) (deriv τ t) P (densityBound M C) (T+M^2)
        (limitRoot m₁ Y₁ Y₂ t) (limit1 m₁ Y₁ Y₂ t) (limit2 m₁ Y₁ Y₂ t)
        (lift Y₁ t) (lift Y₂ t) (potential m₁ τ ν Y₁ Y₂ t) (densityAt m₁ Y₁ Y₂ t) (ν t) := by
  filter_upwards [regular_slices v₁ d,v₁.clock.supported] with t r a
  intro y h
  have q := r h
  have b := q.band
  have g := scale_gauge v₁ d y
  have k (x) (j : x∈Icc (0:ℝ) 1) :
      densityAt m₁ Y₁ Y₂ t x=m₁ t/limitRoot m₁ Y₁ Y₂ t x := by
    rw [densityAt,q.rad j,←mul_div_assoc,Real.mul_self_sqrt b.mpos.le]
  refine ⟨q,⟨g,continuous_const.mul (shell_cont q.cx q.cy 0),jac_pos b.pos,?_⟩,d.positive _,k,
    stress_seam v₁ y.1 (a h)⟩
  intro x
  have e := same_loop (repeat_loop _) g.loop (repeat_on (bdry g.loop).symm)
  rw [←congrFun e x,repeatValue,k _ (rem_mem x)]
  have z := b.pos
  exact (div_le_div_of_nonneg_right b.mass.1 (Real.sqrt_nonneg (2*bound c M))).trans
    (div_le_div_of_nonneg_left b.mpos.le (q.local_loss.data.pos _)
      (Real.le_sqrt_of_sq_le (b.range _).2))

def unitOn (A₀ R₀ W₁ : ℝ → ℝ) (x : ℝ) := wrapped A₀ W₁ x/wrapped A₀ R₀ x^2
def rootOn (A₀ R₀ : ℝ → ℝ) (x : ℝ) := √(wrapped A₀ R₀ x)

theorem wrapped_cont (a : AbsolutelyContinuousOnInterval f 0 1) (e : f 0=f 1)
    (w : RegularGauge P D δ A₀ n₀) : Continuous (wrapped A₀ f) := by
  have j := w.ac (repeat_loop _) (base_congr a (repeat_on e).symm)
  apply continuous_iff_continuousAt.mpr
  intro x
  have k : x-1<x := sub_lt_self _ zero_lt_one
  have l : x<x+1 := lt_add_of_pos_right _ zero_lt_one
  exact (j (x-1) (x+1)).continuousOn.continuousAt
    (mem_of_superset (Icc_mem_nhds k l) Icc_subset_uIcc)

end Balance
end Material
end Recovery

end

/-! ## Transporting the finite stress gradient bound -/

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

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

variable {δ U₀ : ℝ}

variable {I₀ : Set ℝ}

variable {r₀ a₀ b₀ L₀ : ℝ} {N₁ J₁ : ℝ → ℝ → ℝ}

variable {r₁ : ℝ → ℝ}

variable {E₁ : ℕ → ℝ → ℝ}

variable {W : ℝ → (ℝ → ℝ) → ℝ}

variable {A₀ n₀ H₀ : ℝ → ℝ} {A₃ : ℝ → ℝ → ℝ}

variable {A₄ n₄ X₄ : ℝ → ℝ} {d₁ d₂ : ℝ}

variable {v₀ : ℕ → ℝ}

variable {d₃ : ℝ} {W₀ : ℝ → (ℝ → ℝ) → ℝ}

variable {R₃ Z₃ A₅ : ℝ → ℝ}

variable {H₁ H₂ : ℝ}

variable {z₀ : Phase.Slice P}

def stressCap (K B : ℝ) := 2*K+(jacLower K)⁻¹*driftPrice K B
def magnitudeCap (K B : ℝ) :=
  let b := sqCap (stressCap K B)
  rootCap (sumCap b b) (1/K)
def radiusCap (K B : ℝ) := rootCap (magnitudeCap K B) (rootLower K)
def amplitudeCap (K B : ℝ) := rootCap (radiusCap K B) √(rootLower K)
def directorCap (K B : ℝ) := prodCap (stressCap K B) (invCap (magnitudeCap K B) (1/K))

namespace Layer

variable (row : Layer C K m α P D B R₀ W₁ W₂ X V A₀ n₀ L₁)
include row

theorem root_floor (x) : rootLower K≤wrapped A₀ R₀ x := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨(row.flow.local_loss.data.pos _).le,(row.flow.band.range _).1⟩

theorem root_pos' (x) : 0<wrapped A₀ R₀ x :=
  (root_pos row.flow.band.pos).trans_le (row.root_floor x)

theorem limits (x) : wrapped A₀ R₀ x^2∈Icc (1/K) (2*K) :=
  row.flow.band.range _

theorem sphere (x) : wrapped A₀ R₀ x^4=wrapped A₀ W₁ x^2+wrapped A₀ W₂ x^2 :=
  stress_norm row.flow.local_loss.root_eq _

theorem stress (e : f 0=f 1) (i : Phase.AC2 1 f)
    (a : ∀ x,f x^2≤R₀ x^4) (b : ∀ x,deriv f x^2≤diffSq W₁ W₂ x) :
    Rated P α (stressCap K B) (wrapped A₀ f) := by
  have p := row.flow.local_loss
  obtain ⟨q,k⟩ := row.chart.wrapped_ac e i
  have h := gradient_price p row.loss row.flow.band
  have g : Phase.normSq 1 (deriv f)≤total (diffSq W₁ W₂) :=
    intervalIntegral.integral_mono_on zero_le_one i.2 (p.first.2.add p.second.2) (fun x _ => b x)
  have c : α*Phase.normSq P (deriv (wrapped A₀ f))≤(jacLower K)⁻¹*driftPrice K B := by
    apply (mul_le_mul_of_nonneg_left k p.speed.le).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left g p.speed.le).trans h)
      (inv_nonneg.mpr row.chart.pos.le)
  have z := row.flow.band.pos
  refine ⟨row.chart.period,p.speed,q,?_,c.trans (le_add_of_nonneg_left (by positivity))⟩
  intro x
  have r : |wrapped A₀ f x|≤wrapped A₀ R₀ x^2 := by
    apply le_of_sq_le_sq _ (sq_nonneg _)
    rw [sq_abs,←pow_mul,show 2*2=4 by decide]
    exact a _
  have u : 0≤α*Phase.normSq P (deriv (wrapped A₀ f)) := by
    rw [←rms_sq row.chart.period]
    exact mul_nonneg p.speed.le (sq_nonneg _)
  exact (r.trans (row.limits x).2).trans (le_add_of_nonneg_right (u.trans c))

theorem pair_stress :
    Rated P α (stressCap K B) (wrapped A₀ W₁) ∧ Rated P α (stressCap K B) (wrapped A₀ W₂) := by
  have p := row.flow.local_loss
  have g := stress_norm p.root_eq
  exact ⟨row.stress row.seam.1 p.first (fun x => by rw [g];exact le_add_of_nonneg_right (sq_nonneg _))
    (fun _ => le_add_of_nonneg_right (sq_nonneg _)),row.stress row.seam.2.1 p.second
    (fun x => by rw [g];exact le_add_of_nonneg_left (sq_nonneg _))
    (fun _ => le_add_of_nonneg_left (sq_nonneg _))⟩

theorem square_rate : Rated P α (magnitudeCap K B) (fun x => wrapped A₀ R₀ x^2) := by
  have j := row.pair_stress
  have e : Rated P α (sumCap (sqCap (stressCap K B)) (sqCap (stressCap K B)))
      (fun x => (wrapped A₀ R₀ x^2)^2) := by
    simp only [←pow_mul,show 2*2=4 by decide,row.sphere]
    exact j.1.square.add j.2.square
  exact e.rad (one_div_pos.mpr row.flow.band.pos) fun x => (row.limits x).1

theorem root_sq (x) : rootOn A₀ R₀ x^2=wrapped A₀ R₀ x :=
  Real.sq_sqrt (row.root_pos' x).le

theorem root_rate : Rated P α (amplitudeCap K B) (rootOn A₀ R₀) := by
  have e : Rated P α (radiusCap K B) (fun x => rootOn A₀ R₀ x^2) := by
    simp only [row.root_sq]
    exact row.square_rate.rad (root_pos row.flow.band.pos) row.root_floor
  exact e.rad (Real.sqrt_pos.mpr (root_pos row.flow.band.pos)) fun x => Real.sqrt_le_sqrt (row.root_floor x)

theorem unit_rate (i : Rated P α (stressCap K B) (wrapped A₀ f)) :
    Rated P α (directorCap K B) (unitOn A₀ R₀ f) := by
  unfold unitOn
  simp only [div_eq_mul_inv]
  exact i.mul (row.square_rate.recip (one_div_pos.mpr row.flow.band.pos) (fun x => (row.limits x).1))

end Layer

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.layer_ae
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.wrapped_cont
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Layer.stress
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Layer.pair_stress
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Layer.square_rate
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Layer.root_rate
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Layer.unit_rate
