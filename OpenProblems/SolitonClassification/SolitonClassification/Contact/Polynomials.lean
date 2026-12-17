import Mathlib.RingTheory.Polynomial.Basic
import SolitonClassification.ArcJets

/-! Lie derivatives and a finite relation for each polynomial observation. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace ClosedSimilarity.ShapeMoments.Contact
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

section

namespace Observation

open MvPolynomial

variable {ι : Type} (V : ι → MvPolynomial ι ℝ)
abbrev Pol (ι : Type) := MvPolynomial ι ℝ

def Moving (z : ℝ → ι → ℝ) (t r : ℝ) :=
  ∀ i, HasDerivAt (fun s => z s i) (r*eval (z t) (V i)) t

def Next (p q : Pol ι) : Prop :=
  ∀ (z : ℝ → ι → ℝ) (t r : ℝ), Moving V z t r →
    HasDerivAt (fun s => eval (z s) p) (r*eval (z t) q) t

theorem derivative (p : Pol ι) : ∃ q, Next V p q := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,fun z t r _ => ?_⟩
    simpa using hasDerivAt_const t c
  | add p q a b =>
    obtain ⟨u,h⟩ := a
    obtain ⟨v,k⟩ := b
    refine ⟨u+v,fun z t r d => ?_⟩
    simp only [map_add,mul_add]
    exact (h z t r d).add (k z t r d)
  | mul_X p i a =>
    obtain ⟨u,h⟩ := a
    refine ⟨u*X i+p*V i,fun z t r d => ?_⟩
    simp only [map_add,map_mul,eval_X]
    apply ((h z t r d).mul (d i)).congr_deriv
    ring

def readings (p : Pol ι) : ℕ → Pol ι
  | 0 => p
  | n+1 => (derivative V (readings p n)).choose

theorem reading_rate (p : Pol ι) {z : ℝ → ι → ℝ} {t r : ℝ} (d : Moving V z t r)
    (n : ℕ) : HasDerivAt (fun s => eval (z s) (readings V p n))
      (r*eval (z t) (readings V p (n+1))) t := by
  exact (derivative V (readings V p n)).choose_spec z t r d

theorem eval_cont (p : Pol ι) : Continuous (fun z : ι → ℝ => eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C];exact continuous_const
  | add p q a b => simp only [map_add]; exact a.add b
  | mul_X p i a => simp only [map_mul,eval_X]; exact a.mul (continuous_apply i)

/-- A single recurrence works on all trajectories of a given polynomial
system. The later coefficients need not be computed to bound the order. -/
theorem relation {R : Type} [CommRing R] [IsNoetherianRing R] (p : ℕ → R) :
    ∃ n : ℕ, 0<n ∧ ∃ c : Fin n → R, ∑ i, c i * p i = p n := by
  let v (n : ℕ) (i : Fin n) := p i
  let I : ℕ →o Submodule R R := {
    toFun := fun n => Submodule.span R (Set.range (v n))
    monotone' := by
      intro n m h
      apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨i.castLE h,rfl⟩ }
  obtain ⟨m,h⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R) I
  have t : p (m+1) ∈ I (m+1) := by
    rw [←h (m+1) (by omega),h (m+2) (by omega)]
    exact Submodule.subset_span ⟨⟨m+1,by omega⟩,rfl⟩
  exact ⟨m+1,by omega,(Submodule.mem_span_range_iff_exists_fun R (v:=v (m+1))).mp t⟩

end Observation

end

section

namespace Observation
open MvPolynomial
variable {ι : Type} [Fintype ι]

theorem eval_bounded (p : Pol ι) (R : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ z : ι → ℝ, (∀ i, |z i|≤R) → |eval z p|≤C := by
  obtain ⟨C,v⟩ := (isCompact_closedBall (0:ι → ℝ) |R|).exists_bound_of_continuousOn
    (eval_cont p).continuousOn
  refine ⟨|C|,abs_nonneg _,fun z g => ?_⟩
  have q : ‖z‖≤|R| := by
    apply (pi_norm_le_iff_of_nonneg (abs_nonneg R)).mpr
    exact fun i => (Real.norm_eq_abs _).trans_le ((g i).trans (le_abs_self _))
  rw [←Real.norm_eq_abs]
  exact (v z (by simpa [Metric.mem_closedBall] using q)).trans (le_abs_self _)

theorem finite_law (p : ℕ → Pol ι) (R : ℝ) :
    ∃ n : ℕ, 0<n ∧ ∃ B : ℝ, 1≤B ∧
      ∀ (z : ι → ℝ) (A : ℝ), (∀ i, |z i|≤R) → 0≤A →
      (∀ i<n, |eval z (p i)|≤A) → |eval z (p n)|≤B*A := by
  obtain ⟨n,d,c,h⟩ := relation p
  choose M m v using (fun i => eval_bounded (c i) R)
  have s : 0≤∑ i,M i := Finset.sum_nonneg (fun i _ => m i)
  refine ⟨n,d,1+∑ i,M i,by linarith,?_⟩
  intro z A g a b
  rw [←h,map_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, M i*A := by
      apply Finset.sum_le_sum
      intro i _
      rw [map_mul,abs_mul]
      exact mul_le_mul (v i z g) (b i i.isLt) (abs_nonneg _) (m i)
    _ ≤ _ := by rw [←Finset.sum_mul];linarith only [a]

end Observation

end

end ClosedSimilarity.ShapeMoments.Contact
