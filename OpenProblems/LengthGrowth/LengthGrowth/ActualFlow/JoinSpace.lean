import LengthGrowth.ActualFlow.JoinSegment
import LengthGrowth.ActualFlow.JoinMirror

/-! Spatial representatives on the closed moving interval. The first four
entries are continuous and each has the next entry as weak derivative. -/

noncomputable section
open Set MeasureTheory
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 900000

def spatialRep (p : Jet) : Fin 5 → ℝ → ℂ :=
  ![rep (p 0) (p 1), rep (p 1) (p 2), rep (p 2) (p 3), rep (p 3) (p 4), ⇑(p 4)]

def pasteRep (L : ℝ) (p u : Jet) (i : Fin 5) (x : ℝ) : ℂ :=
  pastedJet L x (fun j => spatialRep p j x) (fun j => spatialRep u j (L-x)) i

theorem spatialRep_low (p : Jet) (i : Fin 4) :
    spatialRep p i.castSucc = rep (p i.castSucc) (p i.succ) := by
  fin_cases i <;> rfl

theorem spatialRep_ae {p : Jet} (hp : Compatible p) (i : Fin 5) :
    spatialRep p i =ᵐ[half] ⇑(p i) := by
  fin_cases i
  · exact hp 0
  · exact hp 1
  · exact hp 2
  · exact hp 3
  · exact Filter.EventuallyEq.rfl

theorem spatialRep_segment (L : ℝ) {p : Jet} (hp : Compatible p) (i : Fin 4) :
    Segment L (spatialRep p i.castSucc) (spatialRep p i.succ) := by
  intro x y hx hxy _
  have h : spatialRep p i.succ =ᵐ[volume.restrict (uIoc x y)] ⇑(p i.succ) := by
    rw [uIoc_of_le hxy]
    exact ae_mono (Measure.restrict_mono (fun _ hz => hx.trans_lt hz.1) le_rfl)
      (spatialRep_ae hp _)
  refine ⟨(interval_L2 (Lp.memLp (p i.succ)) hx hxy).1.congr_ae h.symm, ?_⟩
  rw [spatialRep_low, intervalIntegral.integral_congr_ae_restrict h]
  exact rep_ftc _ _ x y hx hxy

theorem cjet_segment (L : ℝ) (n : ℕ) :
    Segment L (fun x => cjet L x n) (fun x => cjet L x (n+1)) := by
  have h := contDiff_infty.mp (cutoff_smooth L) (n+1)
  have hd := h.differentiable_iteratedDeriv n (by exact_mod_cast Nat.lt_succ_self n)
  have c : Continuous (fun x => cjet L x (n+1)) :=
    Complex.continuous_ofReal.comp (h.continuous_iteratedDeriv' _)
  have he (x : ℝ) : HasDerivAt (fun r => cjet L r n) (cjet L x (n+1)) x := by
    unfold cjet
    rw [iteratedDeriv_succ]
    exact (hd x).hasDerivAt.ofReal_comp
  intro x y _ _ _
  exact ⟨c.intervalIntegrable x y,
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => he r)
      (c.intervalIntegrable x y)).symm⟩

private theorem cut_segment (L : ℝ) (j : Fin 5 → ℝ → ℂ)
    (hj : ∀ i : Fin 4, Segment L (j i.castSucc) (j i.succ)) (i : Fin 4) :
    Segment L (fun x => cutJet L x (fun k => j k x) i.castSucc)
      (fun x => cutJet L x (fun k => j k x) i.succ) := by
  have a (n : ℕ) (k : Fin 4) := (cjet_segment L n).mul (hj k)
  fin_cases i
  · exact a 0 0
  · refine ((a 0 1).add (a 1 0)).congr (fun _ => rfl) ?_
    intro x
    change _ = cjet L x 0 * j 2 x + 2 * cjet L x 1 * j 1 x + cjet L x 2 * j 0 x
    ring!
  · refine (((a 0 2).add ((a 1 1).scale 2)).add (a 2 0)).congr ?_ ?_
    all_goals intro x; norm_num [cutJet, show (2:Fin 4).castSucc = 2 from rfl, show (3:Fin 4).castSucc = 3 from rfl,
      show (2:Fin 4).succ = 3 from rfl, show (3:Fin 4).succ = 4 from rfl,
      show (1:Fin 4).succ = 2 from rfl]; ring!
  · refine ((((a 0 3).add ((a 1 2).scale 3)).add ((a 2 1).scale 3)).add (a 3 0)).congr ?_ ?_
    all_goals intro x; norm_num [cutJet, show (2:Fin 4).castSucc = 2 from rfl, show (3:Fin 4).castSucc = 3 from rfl,
      show (2:Fin 4).succ = 3 from rfl, show (3:Fin 4).succ = 4 from rfl,
      show (1:Fin 4).succ = 2 from rfl]; ring!

theorem pasteRep_segment (L : ℝ) {p u : Jet} (hp : Compatible p) (hu : Compatible u)
    (i : Fin 4) :
    Segment L (pasteRep L p u i.castSucc) (pasteRep L p u i.succ) := by
  have left := cut_segment L _ (spatialRep_segment L hp) i
  have right := cut_segment L _ (spatialRep_segment L hu) i
  exact left.add (right.reflected i.val)

theorem pasteRep_ae (L : ℝ) {p u : Jet} (hp : Compatible p) (hu : Compatible u) :
    ∀ᵐ x ∂volume.restrict (Ioc 0 L), ∀ j : Fin 5,
      pasteRep L p u j x = pastedJet L x (fun i => p i x) (fun i => u i (L-x)) j := by
  rw [← Measure.restrict_congr_set (μ := volume) (Ioo_ae_eq_Ioc (a := 0) (b := L))]
  have hl : ∀ᵐ x ∂half, ∀ i, spatialRep p i x = p i x := ae_all_iff.mpr (spatialRep_ae hp)
  have hr : ∀ᵐ x ∂half, ∀ i, spatialRep u i x = u i x := ae_all_iff.mpr (spatialRep_ae hu)
  have sub : volume.restrict (Ioo 0 L) ≤ half := Measure.restrict_mono (fun _ hx => hx.1) le_rfl
  filter_upwards [ae_mono sub hl, ae_mono sub (mirror_eventually L hr),
    ae_restrict_mem measurableSet_Ioo] with x h e hx
  intro j
  rw [pasteRep, funext h, funext (e hx.2)]

theorem pasteRep_trace {L : ℝ} (hL : 1 ≤ L) (p u : Jet) (i : Fin 4) :
    pasteRep L p u i.castSucc 0 = boundary p i ∧
    pasteRep L p u i.castSucc L = (-1 : ℂ)^i.val * boundary u i := by
  constructor
  · rw [pasteRep, pastedJet_left hL (show 0 ≤ L/5 by linarith)]
    exact congrFun (spatialRep_low p i) 0
  · rw [pasteRep, pastedJet, sub_self,
      cutJet_right hL (show 3*L/4 ≤ L by linarith),
      cutJet_left hL (show 0 ≤ 11*L/20 by linarith), zero_add, reverseJet]
    simp only [spatialRep_low, boundary, Fin.val_castSucc]

theorem pasted_space {L : ℝ} (hL : 1 ≤ L) {p u : Jet} (hp : Compatible p) (hu : Compatible u) :
    ∃ P : Fin 5 → ℝ → ℂ,
      (∀ i : Fin 4, ContinuousOn (P i.castSucc) (Icc 0 L)) ∧
      (∀ᵐ x ∂volume.restrict (Ioc 0 L), ∀ j : Fin 5,
        P j x = pastedJet L x (fun i => p i x) (fun i => u i (L-x)) j) ∧
      (∀ i : Fin 4, ∀ x y, 0 ≤ x → x ≤ y → y ≤ L →
        P i.castSucc y - P i.castSucc x = ∫ r in x..y, P i.succ r) ∧
      (∀ i : Fin 4, P i.castSucc 0 = boundary p i ∧
        P i.castSucc L = (-1 : ℂ)^i.val * boundary u i) := by
  refine ⟨pasteRep L p u, ?_, pasteRep_ae L hp hu,
    fun i x y hx hxy hy => (pasteRep_segment L hp hu i x y hx hxy hy).2, pasteRep_trace hL p u⟩
  intro i
  rw [← uIcc_of_le (zero_le_one.trans hL)]
  exact (pasteRep_segment L hp hu i).cont le_rfl (zero_le_one.trans hL) le_rfl

#print axioms pasted_space
#print axioms pasteRep_segment
#print axioms pasteRep_ae
#print axioms pasteRep_trace

end LengthGrowth.RotatingFront.Rows.Join
