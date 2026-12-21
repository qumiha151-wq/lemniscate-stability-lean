import LengthGrowth.TwoEnds.ArmReference

/-! # Sobolev representatives of a pasted field including its four actual origin traces -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge
variable {x y : Jet} {a : Profile} {K : E →L[ℂ] H} {J : D →L[ℂ] H}

variable {η : ℝ}

open Join
variable {L : ℝ → ℝ} {w l : ℝ}

variable {M : ArmModel a}
variable (P : SideWindows l w) (p : Time Free) (q : Time H) (u : Time E) (v : Time H)

def sectionJet (Y : Fin 5 → Forcing) (t : ℝ) : Jet := fun i => Y i t

def EndSection (A : ℝ) (z : Jet) : Prop :=
  ∃ f : Fin 5 → ℝ → ℂ,
    (∀ i : Fin 5, MemLp (f i) 2 (volume.restrict (Ioc 0 A))) ∧
    (∀ i : Fin 4, ContinuousOn (f i.castSucc) (Icc 0 A)) ∧
    (∀ᵐ x ∂volume.restrict (Ioc 0 A), ∀ j : Fin 5, f j x = z j x) ∧
    (∀ i : Fin 4, Segment A (f i.castSucc) (f i.succ)) ∧
    (∀ i : Fin 4, f i.castSucc 0 = boundary z i) ∧
    f 1 A = 0 ∧ f 3 A = 0

theorem SideWindows.origin (hL : ∀ t, 5 ≤ lengthAt l w t) :
    ∀ᵐ t ∂half, ∀ i, boundary (sectionJet (P.space p u) t) i = boundary (p t).val i := by
  filter_upwards [P.central_part p u (fun t => by linarith [hL t])] with t e
  intro i
  have h : start (P.space p u i.castSucc t) (P.space p u i.succ t) =
      start ((p t).val i.castSucc) ((p t).val i.succ) := by
    apply start_local
    filter_upwards [e] with x hx k
    have j : x ≤ lengthAt l w t / 5 := by linarith [hL t]
    exact ⟨hx i.castSucc j,hx i.succ j⟩
  simp only [boundary,sectionJet,rep,prim,h,intervalIntegral.integral_same]

theorem SideWindows.spatial (hL : ∀ t, 5 ≤ lengthAt l w t) :
    ∀ᵐ t ∂half, EndSection (lengthAt l w t) (sectionJet (P.space p u) t) := by
  let L := lengthAt l w
  filter_upwards [ae_all_iff.mpr (P.space_eq p u),P.origin p u hL] with t ht ho
  have k : 1 ≤ L t := by unfold L; linarith [hL t]
  have hj := pasteRep_segment (L t) (show Compatible (p t).val from (p t).property) (u t).property.1
  have he := pasteRep_trace k (p t).val (u t).val
  refine ⟨pasteRep (L t) (p t).val (u t).val,
    pasteRep_memLp k (p t).property (u t).property.1, ?_, ?_, hj,
    fun i => (he i).1.trans (ho i).symm, ?_, ?_⟩
  · intro i
    rw [← uIcc_of_le (zero_le_one.trans k)]
    exact (hj i).cont le_rfl (zero_le_one.trans k) le_rfl
  · have hp := pasteRep_ae (L t) (show Compatible (p t).val from (p t).property) (u t).property.1
    change ∀ᵐ x ∂volume.restrict (Ioc 0 (L t)), _
    rw [← Measure.restrict_congr_set (μ := volume) (Ioo_ae_eq_Ioc (a := 0) (b := L t))] at hp ⊢
    have sub : volume.restrict (Ioo 0 (L t)) ≤ half :=
      Measure.restrict_mono (fun _ hx => hx.1) le_rfl
    filter_upwards [hp,ae_mono sub (ae_all_iff.mpr ht),ae_restrict_mem measurableSet_Ioo]
      with x h₁ h₂ hx
    exact fun j => (h₁ j).trans (h₂ j hx.2).symm
  · exact (he 1).2.trans (by rw [(u t).property.2.1,mul_zero])
  · exact (he 3).2.trans (by rw [(u t).property.2.2,mul_zero])

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.SideWindows.origin
#print axioms LengthGrowth.TwoEnds.SideWindows.spatial
