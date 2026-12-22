import Migration.Carrier.Smoothing.SlabMoments

/-! # The nonlinear terms cost only three spatial derivatives -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Smoothing

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

open ArcGauge
variable {i j : ℕ}


open Frequency LongPeriod CellFourier
variable {k : ℕ} {n : ℤ} {M K : ℝ} {p q : ℤ → Paths a b}
  {f g : ℝ → ℝ → ℝ}

/-- Real fields use the complex algebra via the canonical inclusion. -/
def RealOrder (a b : ℝ) (j : ℕ) (f : ℝ → ℝ → ℝ) :=
  Absolute a b j (fun t x => (f t x:ℂ))

theorem Absolute.const (z : ℂ) : Absolute a b j (fun _ _ => z) :=
  ⟨_,Bound.cap_const _ _ z⟩

theorem Absolute.add (d : Absolute a b j X) (e : Absolute a b j V) :
    Absolute a b j (fun t x => X t x + V t x) := by
  obtain ⟨_,h⟩ := d
  obtain ⟨_,u⟩ := e
  exact ⟨_,h.add u⟩

theorem Absolute.sub (d : Absolute a b j X) (e : Absolute a b j V) :
    Absolute a b j (fun t x => X t x - V t x) := by
  obtain ⟨_,h⟩ := d
  obtain ⟨_,u⟩ := e
  exact ⟨_,h.sub u⟩

theorem Absolute.mul (d : Absolute a b j X) (e : Absolute a b j V) :
    Absolute a b j (fun t x => X t x * V t x) := by
  obtain ⟨_,h⟩ := d
  obtain ⟨_,u⟩ := e
  exact ⟨_,h.mul u⟩

theorem Absolute.pow (d : Absolute a b j X) (k : ℕ) :
    Absolute a b j (fun t x => X t x ^ k) := by
  obtain ⟨_,h⟩ := d
  exact ⟨_,h.cap_pow k⟩

theorem Absolute.conj (d : Absolute a b j X) :
    Absolute a b j (fun t x => star (X t x)) := by
  obtain ⟨_,h⟩ := d
  exact ⟨_,h.cap_star⟩

theorem Absolute.real (d : Absolute a b j X) : RealOrder a b j (fun t x => (X t x).re) := by
  have h := (d.add d.conj).mul (.const (2:ℂ)⁻¹)
  unfold RealOrder
  convert h using 1
  funext t x
  rw [Complex.star_def,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

theorem RealOrder.fixed {v : ℝ → ℝ} (c : Continuous fun s : Icc a b => v s) :
    RealOrder a b j (fun t _ => v t) :=
  fixed_order (u:=fun t => (v t:ℂ)) (Complex.continuous_ofReal.comp c)

theorem RealOrder.const (r : ℝ) : RealOrder a b j (fun _ _ => r) := Absolute.const r

theorem RealOrder.lower (d : RealOrder a b j f) (e : i ≤ j) :
    RealOrder a b i f := Absolute.lower d e

theorem RealOrder.add (d : RealOrder a b j f) (e : RealOrder a b j g) :
    RealOrder a b j (fun t x => f t x + g t x) := by
  simp only [RealOrder,Complex.ofReal_add]
  exact Absolute.add d e

theorem RealOrder.sub (d : RealOrder a b j f) (e : RealOrder a b j g) :
    RealOrder a b j (fun t x => f t x - g t x) := by
  simp only [RealOrder,Complex.ofReal_sub]
  exact Absolute.sub d e

theorem RealOrder.mul (d : RealOrder a b j f) (e : RealOrder a b j g) :
    RealOrder a b j (fun t x => f t x * g t x) := by
  simp only [RealOrder,Complex.ofReal_mul]
  exact Absolute.mul d e

theorem RealOrder.pow (d : RealOrder a b j f) (k : ℕ) :
    RealOrder a b j (fun t x => f t x ^ k) := by
  simp only [RealOrder,Complex.ofReal_pow]
  exact Absolute.pow d k

theorem RealOrder.half (d : RealOrder a b j f) :
    RealOrder a b j (fun t x => f t x / 2) := by
  simp only [div_eq_mul_inv]
  exact d.mul (.const _)

theorem RealOrder.smul (d : RealOrder a b j f) (e : Absolute a b j X) :
    Absolute a b j (fun t x => f t x • X t x) := by
  simp only [Complex.real_smul]
  exact Absolute.mul d e

theorem Absolute.inner (d : Absolute a b j X) (e : Absolute a b j V) :
    RealOrder a b j (fun t x => inner ℝ (X t x) (V t x)) := by
  simp only [real_pair]
  exact (e.mul d.conj).real

end

/-! ## Moments of tangent, normal, curvature and intrinsic gradient -/

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

open ArcGauge
variable {i j : ℕ}


open Frequency LongPeriod CellFourier
variable {k : ℕ} {n : ℤ} {M K : ℝ} {p q : ℤ → Paths a b}
  {f g : ℝ → ℝ → ℝ}

theorem Absolute.agree (u : Absolute a b j X) (e : ∀ t ∈ Icc a b, ∀ x, X t x = Y t x) :
    Absolute a b j Y := by
  have c : family a b X = family a b Y := funext fun q => e _ q.1.property q.2
  rwa [Absolute,← c]

theorem RealOrder.agree (u : RealOrder a b j f) (e : ∀ t ∈ Icc a b, ∀ x, f t x = g t x) :
    RealOrder a b j g :=
  Absolute.agree u (fun t h x => congrArg Complex.ofReal (e t h x))

theorem RealOrder.diff (u : RealOrder a b (j+1) f)
    (h : ∀ t ∈ Icc a b, Differentiable ℝ (f t)) :
    RealOrder a b j (fun t => deriv (f t)) := by
  apply (Absolute.diff u).agree
  intro t v x
  exact ((h t v x).hasDerivAt.ofReal_comp).deriv

theorem RealOrder.integrate (v : RealOrder a b j g) (c : Continuous (family a b f))
    (p : ∀ t ∈ Icc a b, Function.Periodic (f t) (2*π))
    (h : ∀ t ∈ Icc a b, ∀ x, HasDerivAt (f t) (g t x) x) : RealOrder a b (j+1) f :=
  primitive_gain (Complex.continuous_ofReal.comp c)
    (fun t m x => congrArg Complex.ofReal (p t m x)) (fun t e x => (h t e x).ofReal_comp) v

variable (d : EqualFlow a b κ X)
include d

theorem radius_order :
    RealOrder a b j (fun t _ => ArcGauge.stretch (X t)) :=
  RealOrder.fixed (ArcGauge.stretch_cont d.toImmersion)

theorem inverse_speed :
    RealOrder a b j (fun t x => (Flow.speed (X t) x)⁻¹) := by
  have v : RealOrder a b j (fun t _ => (ArcGauge.stretch (X t))⁻¹) :=
    RealOrder.fixed ((ArcGauge.stretch_cont d.toImmersion).inv₀
      (fun q => (stretch_pos d.toImmersion q.property).ne'))
  exact v.agree fun t h x => (congrArg Inv.inv (d.scale t h x)).symm

theorem arc_order (v : Absolute a b (j+1) V) :
    Absolute a b j (fun t => Flow.arcDerivative (X t) (V t)) :=
  (inverse_speed d).smul v.diff

theorem normal_order (u : Absolute a b (j+1) X) :
    Absolute a b j (fun t => Flow.normal (X t)) :=
  (Absolute.const Complex.I).mul (arc_order d u)

theorem bend_order (u : Absolute a b (j+2) X) :
    RealOrder a b j (fun t => Flow.curvature (X t)) := by
  have n := normal_order d (j:=j) (u.lower (Nat.le_succ _))
  have v := arc_order d (j:=j) (arc_order d (j:=j+1) u)
  exact (n.inner v).agree fun _ _ x => (curvature_inner _ x).symm

theorem gradient_order (u : Absolute a b (j+3) X) :
    RealOrder a b j (fun t => Flow.curvatureGradient (X t)) := by
  have k := (bend_order d (j:=j+1) u).diff (fun _ h x => (bend_d d h x).differentiableAt)
  exact ((inverse_speed d).mul k).agree fun _ _ _ => (smul_eq_mul ..).symm

end

/-! ## A three derivative bound for the nonlinear part -/

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

open ArcGauge
variable {i j : ℕ}


open Frequency LongPeriod CellFourier
variable {k : ℕ} {n : ℤ} {M K : ℝ} {p q : ℤ → Paths a b}
  {f g : ℝ → ℝ → ℝ}

variable (d : EqualFlow a b κ X) (u : Absolute a b (j+3) X)
include d u

theorem cost_order : RealOrder a b j (fun t => cost κ (X t)) := by
  have v := bend_order d (j:=j) (u.lower (Nat.le_succ _))
  exact (((gradient_order d u).pow 2).add ((RealOrder.const κ).mul (v.pow 2))).sub
    (v.pow 4).half

theorem potential_order : RealOrder a b (j+1) (fun t => potential κ (X t)) := by
  have v : RealOrder a b j (fun t _ => dilationRate κ (X t)) :=
    RealOrder.fixed (dilation_cont d.toImmersion κ)
  exact (((radius_order d).mul (cost_order d u)).add v).integrate
    (potential_cont d.toImmersion κ) (fun _ h => potential_periodic d.toImmersion h κ)
      (fun _ h => potential_d d h)

/-- The nonlinear part loses three powers; the leading part has four. -/
theorem remainder_order : Absolute a b j (fun t => remainder κ (X t)) := by
  have k := bend_order d (j:=j) (u.lower (Nat.le_succ _))
  have p := (potential_order d u).lower (Nat.le_succ j)
  have m := u.lower (show j+1 ≤ j+3 by omega)
  have x := ((RealOrder.const κ).mul k).sub (((RealOrder.const 3).mul (k.pow 3)).half)
  have y := p.sub (((RealOrder.const 4).mul k).mul (gradient_order d u))
  exact (x.smul (normal_order d m)).add (y.smul (arc_order d m))

end

end Smoothing

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Smoothing.Absolute.real
#print axioms MigrationGeometry.Carrier.Smoothing.Absolute.inner
#print axioms MigrationGeometry.Carrier.Smoothing.arc_order
#print axioms MigrationGeometry.Carrier.Smoothing.gradient_order
#print axioms MigrationGeometry.Carrier.Smoothing.cost_order
#print axioms MigrationGeometry.Carrier.Smoothing.potential_order
#print axioms MigrationGeometry.Carrier.Smoothing.remainder_order
