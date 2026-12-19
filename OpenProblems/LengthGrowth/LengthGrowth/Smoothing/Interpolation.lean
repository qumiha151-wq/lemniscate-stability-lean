import LengthGrowth.Smoothing.MeanControl

/-! # Discrete interpolation and a single scale for all lower orders -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff
open LengthGrowth LengthGrowth.ActualFlow
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace LengthGrowth.Smoothing


theorem convex_max {b : ℕ → ℝ} (cv : ∀ i,2*b (i+1) ≤ b i+b (i+2))
    {n : ℕ} {B : ℝ} (z : b 0≤B) (e : b n≤B) {i : ℕ} (le : i≤n) : b i≤B := by
  have r : ∀ j : ℕ,j≤n → b (j+1)≤b j ∨ b j≤B := by
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self => exact Or.inr e
    | of_succ j hj ih =>
      rcases ih with h|h
      · exact Or.inl (by linarith only [cv j,h])
      rcases le_total (b j) (b (j+1)) with l|l
      · exact Or.inr (l.trans h)
      exact Or.inl l
  induction i with
  | zero => exact z
  | succ i ih =>
    rcases r (i+1) le with d|d
    · linarith only [cv i,d,ih (by omega)]
    exact d

theorem interpolated (g : PeriodicRegularPosition) {m i : ℕ} (le : i≤m)
    {B H : ℝ} (hp : 1≤H) (cap : A g 0 ≤ B) (top : A g m ≤ B*H^(4*m)) :
    A g i ≤ B*H^(4*i) := by
  have h : 0<H := zero_lt_one.trans_le hp
  let b (j : ℕ) := A g j/H^(4*j)
  have cv (j : ℕ) : 2*b (j+1) ≤ b j+b (j+2) := by
    have c : b (j+1)^2 ≤ b j*b (j+2) := by
      unfold b
      rw [div_pow,div_mul_div_comm,←pow_mul,←pow_add,
        show 4*(j+1)*2=4*j+4*(j+2) by omega]
      exact div_le_div_of_nonneg_right (log_convexity g j) (by positivity)
    have u : 0 ≤ b j := div_nonneg (A_nonneg g _) (by positivity)
    have v : 0 ≤ b (j+2) := div_nonneg (A_nonneg g _) (by positivity)
    apply le_of_sq_le_sq _ (add_nonneg u v)
    nlinarith only [c,sq_nonneg (b j-b (j+2))]
  have z : b 0≤B := by simpa [b] using cap
  have e : b m≤B := (div_le_iff₀ (by positivity : 0<H^(4*m))).mpr top
  exact (div_le_iff₀ (by positivity : 0<H^(4*i))).mp (convex_max cv z e le)

structure Scale (g : PeriodicRegularPosition) (m : ℕ) (B H : ℝ) : Prop where
  b : 1≤B
  h : 1≤H
  top : H^(4*m)=1+A g m
  lower : ∀ i : ℕ,i≤m → A g i ≤ B*H^(4*i)

theorem make_scale (g : PeriodicRegularPosition) {m : ℕ} (mp : 0<m)
    {B : ℝ} (bp : 1≤B) (cap : A g 0≤B) : ∃ H,Scale g m B H := by
  let H := (1+A g m)^((↑(4*m):ℝ)⁻¹)
  have k : 1 ≤ 1+A g m := le_add_of_nonneg_right (A_nonneg g _)
  have hp : 1≤H := Real.one_le_rpow k (by positivity)
  have q : H^(4*m)=1+A g m :=
    Real.rpow_inv_natCast_pow (zero_le_one.trans k) (by omega)
  refine ⟨H,bp,hp,q,fun i hi => interpolated g hi hp cap ?_⟩
  rw [q]
  exact (le_add_of_nonneg_left zero_le_one).trans
    (le_mul_of_one_le_left (zero_le_one.trans k) bp)

end LengthGrowth.Smoothing

#print axioms LengthGrowth.Smoothing.make_scale
