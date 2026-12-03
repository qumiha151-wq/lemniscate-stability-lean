import Migration.BiharmonicUniform
import Mathlib.Analysis.SumIntegralComparisons

noncomputable section
open Set MeasureTheory Filter
namespace MigrationGeometry.BiharmonicCircle

/-- The sum at integers up to N of a continuous unimodal profile is at most
its integral on the same finite interval plus one copy of its peak. -/
theorem unimodal_sum_range {f : ℝ→ℝ} {c : ℝ} (hc : 0≤c) (cf : Continuous f)
    (inc : MonotoneOn f (Icc 0 c)) (dec : AntitoneOn f (Ici c)) (N : ℕ) :
    ∑ k ∈ Finset.range (N+1), f k ≤ (∫ x in (0:ℝ)..N, f x)+f c := by
  let A := fun x:ℝ=>f (min x c)
  let B := fun x:ℝ=>f (max x c)
  have split (x : ℝ) : f x=A x+B x-f c := by
    dsimp [A,B]; rcases le_total x c with h|h
    · rw [min_eq_left h,max_eq_right h]; ring
    · rw [min_eq_right h,max_eq_left h]; ring
  have ca : Continuous A := cf.comp (continuous_id.min continuous_const)
  have cb : Continuous B := cf.comp (continuous_id.max continuous_const)
  have monoA : MonotoneOn A (Icc 0 (0+(N:ℝ))) := by
    intro x hx y hy h
    exact inc ⟨le_min hx.1 hc,min_le_right ..⟩ ⟨le_min hy.1 hc,min_le_right ..⟩ (min_le_min_right _ h)
  have monoB : AntitoneOn B (Icc 0 (0+(N:ℝ))) := by
    intro x _ y _ h
    exact dec (mem_Ici.mpr (le_max_right x c)) (mem_Ici.mpr (le_max_right y c)) (max_le_max_right c h)
  have u := monoA.sum_le_integral
  have v := monoB.sum_le_integral
  simp only [zero_add] at u v
  have capA : A N≤f c := inc ⟨le_min (Nat.cast_nonneg _) hc,min_le_right ..⟩ ⟨hc,le_rfl⟩ (min_le_right ..)
  have atZero : B 0=f c := by simp [B,max_eq_right hc]
  have seq : ∑ k ∈ Finset.range (N+1),f k =
      (∑ k ∈ Finset.range N,A k)+A N+(∑ k ∈ Finset.range N,B (k+1:ℕ))+B 0-((N:ℝ)+1)*f c := by
    calc _ = ∑ k ∈ Finset.range (N+1),(A k+B k-f c) := by apply Finset.sum_congr rfl; intro i _; exact split _
         _ = _ := by
           rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_range_succ (f:=fun i:ℕ=>A i),
             Finset.sum_range_succ' (f:=fun i:ℕ=>B i)]
           simp [nsmul_eq_mul]
           ring
  have area : (∫ x in (0:ℝ)..N,f x) = (∫ x in (0:ℝ)..N,A x)+(∫ x in (0:ℝ)..N,B x)-(N:ℝ)*f c := by
    calc _ = ∫ x in (0:ℝ)..N,A x+B x-f c := by apply intervalIntegral.integral_congr; intro x _; exact split x
         _ = _ := by
           rw [intervalIntegral.integral_sub (f:=fun x=>A x+B x) (g:=fun _=>f c) ((ca.add cb).intervalIntegrable ..) intervalIntegrable_const,
             intervalIntegral.integral_add (ca.intervalIntegrable ..) (cb.intervalIntegrable ..)]
           simp
  rw [seq,area,atZero]
  linarith only [u,v,capA]

theorem unimodal_tsum {f : ℝ→ℝ} {c : ℝ} (hc : 0≤c) (cf : Continuous f)
    (inc : MonotoneOn f (Icc 0 c)) (dec : AntitoneOn f (Ici c))
    (nonneg : ∀x∈Ici 0,0≤f x) (intg : IntegrableOn f (Ioi 0))
    (summ : Summable (fun k:ℕ=>f k)) :
    ∑' k:ℕ,f k ≤ (∫ x in Ioi 0,f x)+f c := by
  apply le_of_tendsto summ.hasSum.tendsto_sum_nat
  apply Filter.Eventually.of_forall
  intro n
  cases n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    exact add_nonneg (setIntegral_nonneg measurableSet_Ioi (fun x hx=>nonneg x (mem_Ici.mpr (mem_Ioi.mp hx).le))) (nonneg c hc)
  | succ n =>
    apply (unimodal_sum_range hc cf inc dec n).trans
    apply add_le_add_left
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
    apply setIntegral_mono_set intg _ Ioc_subset_Ioi_self.eventuallyLE
    exact (ae_restrict_mem measurableSet_Ioi).mono fun x hx=>nonneg x (mem_Ici.mpr (mem_Ioi.mp hx).le)

end MigrationGeometry.BiharmonicCircle
#print axioms MigrationGeometry.BiharmonicCircle.unimodal_tsum
