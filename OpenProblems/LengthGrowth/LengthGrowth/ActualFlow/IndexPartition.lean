import LengthGrowth.ActualFlow.LocalIndexEstimates
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
open Set Finset
namespace LengthGrowth.ActualFlow.RectangularSpectrum

private theorem finite_holder {ι : Type*} (S : Finset ι) (h m : ι → ℝ) {p q : ℝ}
    (hpq : Real.HolderConjugate p q) (hh : ∀i,0≤h i) (hm : ∀i,0≤m i) :
    ∑ i ∈ S, (h i)^(1/p)*(m i)^(1/q) ≤ (∑ i ∈ S,h i)^(1/p)*(∑ i ∈ S,m i)^(1/q) := by
  have b := Real.inner_le_Lp_mul_Lq_of_nonneg S hpq
    (f:=fun i=>(h i)^(1/p)) (g:=fun i=>(m i)^(1/q))
    (fun i _=>Real.rpow_nonneg (hh i) _) (fun i _=>Real.rpow_nonneg (hm i) _)
  simpa only [←Real.rpow_mul (hh _) ,←Real.rpow_mul (hm _),one_div_mul_cancel hpq.pos.ne',
    one_div_mul_cancel hpq.symm.pos.ne',Real.rpow_one] using b

/-- Count full cells directly.  Each uses either a unit of normalized curvature
mass or a unit of normalized force mass, with the length powers prescribed by scaling. -/
theorem full_cells_le {ι : Type*} (S : Finset ι) (h m d : ι → ℝ)
    (hh : ∀i,0≤h i) (hm : ∀i,0≤m i) (hd : ∀i,0≤d i)
    (charge : ∀i∈S,1≤h i*m i ∨ 1≤(h i)^5*d i) :
    (S.card:ℝ) ≤ (∑i∈S,h i)^(1/2:ℝ)*(∑i∈S,m i)^(1/2:ℝ)+
      (∑i∈S,h i)^(5/6:ℝ)*(∑i∈S,d i)^(1/6:ℝ) := by
  have s₁ := finite_holder S h m (show Real.HolderConjugate 2 2 by
    norm_num [Real.holderConjugate_iff]) hh hm
  have s₂ := finite_holder S h d (show Real.HolderConjugate (6/5) 6 by
    norm_num [Real.holderConjugate_iff]) hh hd
  rw [show (1/(6/5):ℝ)=5/6 by norm_num] at s₂
  have c (i) (hi : i∈S) : (1:ℝ)≤(h i)^(1/2:ℝ)*(m i)^(1/2:ℝ)+
      (h i)^(5/6:ℝ)*(d i)^(1/6:ℝ) := by
    rcases charge i hi with e|e
    · have b:=Real.one_le_rpow e (show (0:ℝ)≤1/2 by norm_num)
      rw [Real.mul_rpow (hh _) (hm _)] at b
      exact b.trans (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg (hh _) _) (Real.rpow_nonneg (hd _) _)))
    · have b:=Real.one_le_rpow e (show (0:ℝ)≤1/6 by norm_num)
      rw [Real.mul_rpow (pow_nonneg (hh _) _) (hd _),←Real.rpow_natCast,←Real.rpow_mul (hh _)] at b
      norm_num at b
      exact b.trans (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg (hh _) _) (Real.rpow_nonneg (hm _) _)))
  have b:=Finset.sum_le_sum c
  rw [Finset.sum_add_distrib] at b
  simpa using b.trans (add_le_add s₁ s₂)

/-- A strictly negative subspace injects into the two scalar endpoint evaluations
on each cell as soon as their simultaneous vanishing forces nonnegative energy. -/
theorem clamped_negative_dimension {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : V → ℝ) (N : Submodule ℝ V) {n : ℕ}
    (J : V →ₗ[ℝ] (Fin n × Fin 2 → ℝ))
    (neg : ∀v∈N, v≠0 → Q v<0) (clamp : ∀v,J v=0 → 0≤Q v) :
    Module.finrank ℝ N≤2*n := by
  let f := J.comp N.subtype
  have inj : Function.Injective f := by
    intro x y e
    by_contra h
    have ne : (x:V)-(y:V)≠0 := sub_ne_zero.mpr (fun hxy=>h (Subtype.ext hxy))
    have j : J ((x:V)-(y:V))=0 := by
      rw [map_sub,sub_eq_zero];exact e
    exact (clamp _ j).not_gt (neg _ (N.sub_mem x.property y.property) ne)
  simpa [Module.finrank_pi,Nat.mul_comm] using f.finrank_le_finrank_of_injective inj

/-- Combining the two endpoint traces per cell with the full-cell count gives
the two-mass estimate, allowing one additional terminal cell of any size. -/
theorem index_from_cell_masses {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : V → ℝ) (N : Submodule ℝ V) {n : ℕ} (h m d : Fin n → ℝ)
    (hh : ∀i,0≤h i) (hm : ∀i,0≤m i) (hd : ∀i,0≤d i)
    (charge : ∀i,1≤h i*m i ∨ 1≤(h i)^5*d i)
    (J : V →ₗ[ℝ] (Fin (n+1) × Fin 2 → ℝ))
    (neg : ∀v∈N, v≠0 → Q v<0) (clamp : ∀v,J v=0 → 0≤Q v) :
    (Module.finrank ℝ N:ℝ) ≤ 2 + 2*((∑i,h i)^(1/2:ℝ)*(∑i,m i)^(1/2:ℝ))+
      2*((∑i,h i)^(5/6:ℝ)*(∑i,d i)^(1/6:ℝ)) := by
  have b := full_cells_le univ h m d hh hm hd (fun i _=>charge i)
  simp only [card_univ,Fintype.card_fin] at b
  have a := clamped_negative_dimension Q N J neg clamp
  have a' : (Module.finrank ℝ N:ℝ)≤2*((n:ℝ)+1) := by exact_mod_cast a
  linarith

end LengthGrowth.ActualFlow.RectangularSpectrum
#print axioms LengthGrowth.ActualFlow.RectangularSpectrum.full_cells_le
#print axioms LengthGrowth.ActualFlow.RectangularSpectrum.clamped_negative_dimension
#print axioms LengthGrowth.ActualFlow.RectangularSpectrum.index_from_cell_masses
