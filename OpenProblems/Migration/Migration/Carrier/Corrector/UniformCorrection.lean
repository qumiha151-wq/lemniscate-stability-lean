import Migration.Carrier.Corrector.NonlinearSolve

/-! # Uniform nonlinear stability at zero initial discrepancy and the length perturbation -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Corrector

section
open Wiener Comparison Damped
variable {a b K A B H M D S L μ ρ δ : ℝ} {N : ℤ} {i j : ℕ}
  {f g u v W E : Wiener.Field a b}

open Evolution Frequency LongPeriod CellFourier
variable {l : a ≤ b} {V : Wiener.Field a b} {R : BaseJet a b} {T : Action a b}

variable {α : Site → ℝ}

theorem Correction.enlarge (p : Correction l N j R V u M) (d : M ≤ H) :
    Correction l N j R V u H :=
  ⟨p.regular,fun i t => (p.bounds i t).enlarge d,p.start,p.positive,p.equation⟩

def loss (S μ B : ℝ) := exp (μ*S)*B*2

theorem uniform_loss (b₀ : 0 ≤ B) (m : 0 ≤ M) (d : 0 ≤ μ)
    (l : a ≤ b) (p : Icc a b ⊆ Icc 0 S) :
    scaleLoss a b μ B (2*M) ≤ loss S μ B * M := by
  have u := (p (left_mem_Icc.mpr l)).1
  have v := (p (right_mem_Icc.mpr l)).2
  have t : swell a b μ ≤ exp (μ*S) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) d)
  unfold scaleLoss loss
  exact (mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ B*(2*M))).trans
    (le_of_eq (by ring))

theorem threshold (m : 0 < δ) (h : 0 ≤ H) :
    ∃ r, 0 < r ∧ r ≤ δ ∧ ∀ {M}, 0 ≤ M → M ≤ r → H*M ≤ δ := by
  refine ⟨min δ (δ/(H+1)),by positivity,min_le_left _ _,?_⟩
  intro M l d
  have r := (le_div_iff₀ (by positivity : 0 < H+1)).mp (d.trans (min_le_right _ _))
  linarith

end

/-! ## A uniform correction for small defects at every period -/

section
open Wiener Comparison Damped
variable {a b K A B H M D S L μ ρ δ : ℝ} {N : ℤ} {i j : ℕ}
  {f g u v W E : Wiener.Field a b}

open Evolution Frequency LongPeriod CellFourier
variable {l : a ≤ b} {V : Wiener.Field a b} {R : BaseJet a b} {T : Action a b}

variable {α : Site → ℝ}

def Corrects (S : ℝ) (j : ℕ) (α : Site → ℝ) (K δ H : ℝ) : Prop :=
  ∀ {a b : ℝ} (l : a ≤ b), Icc a b ⊆ Icc 0 S → ∀ {N : ℤ}, 0 < N →
    ∀ {R : BaseJet a b} {V : Wiener.Field a b} {M}, Bounded N j R K →
      Cap N j (coeff R - material α N) δ → Cap N j (original V R) M → M ≤ δ →
      ∃ u, Correction l N j R V u (H*M)

theorem uniform_correction (x : UniformInverse S j α) (k : 1 ≤ K) :
    ∃ δ H, 0 < δ ∧ 0 ≤ H ∧ Corrects S j α K δ H := by
  obtain ⟨d,B,R,p,o,q,g⟩ := x
  have y := zero_le_one.trans k
  obtain ⟨A,t,w⟩ := fixed_prices (input_nn y)
  obtain ⟨L,δ,z,b₀,c⟩ := choose_margin y t o q
  have s : 1 ≤ L := q.trans z
  let μ := d*L^4
  have m : 0 ≤ μ := by unfold μ; positivity
  have e : 0 ≤ loss S μ B := by unfold loss; positivity
  obtain ⟨r,h,v,u⟩ := threshold b₀ e
  refine ⟨r,loss S μ B,h,e,?_⟩
  intro a b l j₀ N n F V M d₀ e₀ i₀ k₀
  obtain ⟨T,f⟩ := g L z l j₀ n
  have a₀ := uniform_loss o i₀.nn m l j₀
  have a₁ := a₀.trans (u i₀.nn k₀)
  have j₁ := i₀.enlarge (le_of_eq (show M=2*M/2 by ring))
  obtain ⟨Y,r⟩ := solve_correction f m s d₀ n w c (e₀.enlarge v) a₁ j₁
  exact ⟨Y,r.enlarge a₀⟩

theorem positive_correction (h : Smooth α)
    (p : ∀ q : Site, q.1 ∈ Icc 0 S → 0 < α q) (j : ℕ) (k : 1 ≤ K) :
    ∃ δ H, 0 < δ ∧ 0 ≤ H ∧ Corrects S j α K δ H :=
  uniform_correction (variable_inverse h p j) k

end

/-! ## Adding a constant length penalty while retaining the same data -/

section
open Wiener Comparison Damped
variable {a b K A B H M D S L μ ρ δ : ℝ} {N : ℤ} {i j : ℕ}
  {f g u v W E : Wiener.Field a b}

open Evolution Frequency LongPeriod CellFourier
variable {l : a ≤ b} {V : Wiener.Field a b} {R : BaseJet a b} {T : Action a b}

variable {α : Site → ℝ}

def penalize (R : BaseJet a b) (κ : ℝ) : BaseJet a b :=
  {R with penalty := fun _ => (κ:ℂ)}

theorem Bounded.penalize (x : Bounded N j R K) {κ : ℝ} (p : |κ| ≤ 1) :
    Bounded N j (Corrector.penalize R κ) K := by
  refine ⟨x.one,x.first,x.inv,x.unit,x.second,x.third,x.fourth,x.tangent,?_⟩
  apply (Wiener.Bound.cap_const _ _ (κ:ℂ)).enlarge
  simpa only [Complex.norm_real,Real.norm_eq_abs] using p.trans x.one

theorem penalty_price (x : Bounded N j R K) (z : R.penalty = 0)
    (e : Cap N j (original V R) M) (κ : ℝ) :
    Cap N j (original V (penalize R κ)) (M+|κ| *K^3) := by
  have r : original V (penalize R κ) = original V R -
      (κ:ℂ) • (R.z⁻¹*star R.z⁻¹*R.z₂) := by
    funext p
    simp only [original,coeff,lower,probes,Arguments.lowPart,arg,penalize,z,
      reciprocalSquare,Pi.smul_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,
      Pi.zero_apply,Pi.inv_apply,Pi.star_apply,smul_eq_mul,Complex.star_def]
    ring
  have t := ((x.inv.mul x.inv.cap_star).mul x.second).smul (κ:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,show K*K*K = K^3 by ring] at t
  rw [r]
  exact e.sub t

end

end Corrector

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Corrector.uniform_loss
#print axioms MigrationGeometry.Carrier.Corrector.threshold
#print axioms MigrationGeometry.Carrier.Corrector.uniform_correction
#print axioms MigrationGeometry.Carrier.Corrector.positive_correction
#print axioms MigrationGeometry.Carrier.Corrector.Bounded.penalize
#print axioms MigrationGeometry.Carrier.Corrector.penalty_price
