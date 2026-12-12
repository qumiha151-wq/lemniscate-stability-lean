import LengthGrowth.ActualFlow.JoinSpace

/-! Square integrability of the pasted representatives, including the highest weak derivative. -/

noncomputable section
open Set MeasureTheory
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 800000

private theorem cut_mem {L : ℝ} (hL : 1 ≤ L) {μ : Measure ℝ} {y : ℝ → ℝ} (hy : Continuous y)
    {p : Fin 5 → ℝ → ℂ} (hp : ∀ i, MemLp (p i) 2 μ) (i : Fin 5) :
    MemLp (fun x => cutJet L (y x) (fun j => p j x) i) 2 μ := by
  have c (n : ℕ) : Continuous (fun x => cjet L (y x) n) :=
    Complex.continuous_ofReal.comp
      (((contDiff_infty.mp (cutoff_smooth L) n).continuous_iteratedDeriv' n).comp hy)
  have m (n : ℕ) (j : Fin 5) (hn : n ≤ 4) :
      MemLp (fun x => cjet L (y x) n * p j x) 2 μ := by
    refine (hp j).of_le_mul (c := bound)
      ((c n).aestronglyMeasurable.mul (hp j).1) (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, cjet, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((cutoff_bound hL _ hn).trans
      (div_le_self bound_nonneg (one_le_pow₀ hL))) (norm_nonneg _)
  have w (a : ℂ) (n : ℕ) (j : Fin 5) (hn : n ≤ 4) :
      MemLp (fun x => a * cjet L (y x) n * p j x) 2 μ := by
    simpa only [mul_assoc] using (m n j hn).const_mul a
  fin_cases i
  · exact m 0 0 (by decide)
  · exact (m 0 1 (by decide)).add (m 1 0 (by decide))
  · exact ((m 0 2 (by decide)).add (w 2 1 1 (by decide))).add (m 2 0 (by decide))
  · exact (((m 0 3 (by decide)).add (w 3 1 2 (by decide))).add
      (w 3 2 1 (by decide))).add (m 3 0 (by decide))
  · exact ((((m 0 4 (by decide)).add (w 4 1 3 (by decide))).add
      (w 6 2 2 (by decide))).add (w 4 3 1 (by decide))).add (m 4 0 (by decide))

theorem pastedJet_memLp {L : ℝ} (hL : 1 ≤ L) (p u : Jet) (i : Fin 5) :
    MemLp (fun x => pastedJet L x (fun j => p j x) (fun j => u j (L-x)) i)
      2 (volume.restrict (Ioc 0 L)) := by
  rw [← Measure.restrict_congr_set (μ := volume) (Ioo_ae_eq_Ioc (a := 0) (b := L))]
  let μ := volume.restrict (Ioo 0 L)
  have sub : μ ≤ half := Measure.restrict_mono (fun _ hx => hx.1) le_rfl
  have hp (j : Fin 5) : MemLp (p j) 2 μ := (Lp.memLp _).mono_measure sub
  have hu (j : Fin 5) : MemLp (fun x => u j (L-x)) 2 μ := by
    refine ((Lp.memLp (mirror L (u j))).mono_measure sub).ae_eq ?_
    filter_upwards [ae_mono sub (mirror_ae L (u j)), ae_restrict_mem measurableSet_Ioo]
      with x he hx
    rw [he, if_pos hx.2]
  have l := cut_mem hL (y := id) continuous_id (p := fun j => ⇑(p j)) hp i
  have r := cut_mem hL (y := fun x => L-x) (continuous_const.sub continuous_id)
    (p := fun j x => u j (L-x)) hu i
  exact l.add (r.const_mul ((-1 : ℂ)^i.val))

theorem pasteRep_memLp {L : ℝ} (hL : 1 ≤ L) {p u : Jet} (hp : Compatible p) (hu : Compatible u)
    (i : Fin 5) : MemLp (pasteRep L p u i) 2 (volume.restrict (Ioc 0 L)) := by
  refine (pastedJet_memLp hL p u i).ae_eq ?_
  filter_upwards [pasteRep_ae L hp hu] with x hx
  exact (hx i).symm

#print axioms pastedJet_memLp
#print axioms pasteRep_memLp

end LengthGrowth.RotatingFront.Rows.Join
