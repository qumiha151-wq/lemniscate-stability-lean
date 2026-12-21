import LengthGrowth.TwoEnds.ArmTrace
import LengthGrowth.ActualFlow.JoinTime

/-! # Weak differentiation at fixed outward distance including reflection velocity -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.TwoEnds
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront
open LengthGrowth.RotatingFront.Rows

open Edge Join
variable {a w η : ℝ} {A : Free →L[ℂ] H} {p : Time Free} {u : Time E}
  {q v : Time H} {g j : Forcing}

def armTest (z : Test a w) (η : ℝ)
    (p : Time Free) (q : Time H) (u : Time E) (v : Time H) (t x : ℝ) : ℂ :=
  let L := lengthAt a w t
  density η (z.f (t,x)) (z.dt t x)
    (pastedJet L x (piece p t x) (piece u t (L-x)) 0)
    (pastedRate L w x (piece p t x) (piece u t (L-x)) (q t x) (v t (L-x)))

theorem arm_test_value (z : Test a w) (η : ℝ)
    (p : Time Free) (q : Time H) (u : Time E) (v : Time H) (t x : ℝ) :
    let L := lengthAt a w t
    let y := L-x
    armTest z η p q u v t x =
      pairFn η z.left z.dleft (fun r => (p r).val 0) q t x +
      (pairFn η z.right z.dright (fun r => (u r).val 0) v t y +
        (w:ℂ) * (conj (z.f (t,L-y)) * cutJet L y (piece u t y) 1 -
          conj (z.dx t (L-y)) * cutJet L y (piece u t y) 0)) := by
  simp only [armTest,pairFn,density,Test.left,Test.dleft,Test.right,Test.dright,
    pastedJet,pastedRate,reverseJet,Pi.add_apply,sub_sub_cancel,Fin.val_zero,pow_zero,
    one_mul,map_add,map_mul,Complex.conj_ofReal]
  have cz (L x : ℝ) (d : Fin 5 → ℂ) :
      cutJet L x d 0 = (cutoff L x : ℂ) * d 0 := by simp [cutJet]
  simp only [cz,piece]
  ring

theorem arm_test_section (z : Test a w) (η : ℝ)
    (p : Time Free) (q : Time H) (u : Time E) (v : Time H) (t : ℝ)
    (hL : 1 ≤ lengthAt a w t)
    (hf : IntegrableOn (pairFn η z.left z.dleft (fun r => (p r).val 0) q t)
      (Ioc 0 (lengthAt a w t)))
    (hg : IntegrableOn (pairFn η z.right z.dright (fun r => (u r).val 0) v t)
      (Ioc 0 (lengthAt a w t))) :
    let I := Ioc 0 (lengthAt a w t)
    IntegrableOn (armTest z η p q u v t) I ∧
    (∫ x in I, armTest z η p q u v t x) =
      (∫ x in I, pairFn η z.left z.dleft (fun r => (p r).val 0) q t x) +
      ∫ x in I, pairFn η z.right z.dright (fun r => (u r).val 0) v t x := by
  obtain ⟨hr,hs,he⟩ := transfer z hL (u t)
  exact balance (zero_le_one.trans hL) hf hg hr hs he (w:ℂ) (arm_test_value z η p q u v t)

theorem arm_test_integral (ha : 1 ≤ a) (hw : 0 ≤ w)
    (h : Response A η g p q) (k : Response evenA η j u v) (z : Test a w) :
    (∀ t, IntegrableOn (armTest z η p q u v t) (Ioc 0 (lengthAt a w t))) ∧
    Integrable (fun t => ∫ x in Ioc 0 (lengthAt a w t), armTest z η p q u v t x) half ∧
    (∫ t, (∫ x in Ioc 0 (lengthAt a w t), armTest z η p q u v t x) ∂half) = 0 := by
  obtain ⟨⟨l⟩,⟨r⟩⟩ := z.both ha hw
  obtain ⟨li,lt,lz⟩ := chart_integral h l.smooth l.support l.repr (lengthAt a w)
    z.left_far z.left_past
  obtain ⟨ri,rt,rz⟩ := chart_integral k r.smooth r.support r.repr (lengthAt a w)
    z.right_far z.right_past
  have hl (t : ℝ) : 1 ≤ lengthAt a w t :=
    ha.trans (le_add_of_nonneg_right (mul_nonneg hw (le_max_right _ _)))
  have hs (t) := arm_test_section z η p q u v t (hl t) (li t) (ri t)
  refine ⟨fun t => (hs t).1,(lt.add rt).congr (Eventually.of_forall fun t => (hs t).2.symm),?_⟩
  simp_rw [fun t => (hs t).2]
  rw [integral_add lt rt,lz,rz,add_zero]

theorem arm_time_weak (ha : 1 ≤ a) (hw : 0 ≤ w)
    (P : SideWindows a w)
    (h : Response A η g p q) (k : Response evenA η j u v) :
    WeakOn a w η (P.space p u 0) (P.time p q u v) := by
  intro z
  let L := lengthAt a w
  let B := pairFn η (fun t x => z.f (t,x)) z.dt (P.space p u 0) (P.time p q u v)
  have he : ∀ᵐ t ∂half, armTest z η p q u v t =ᵐ[volume.restrict (Ioc 0 (L t))] B t := by
    filter_upwards [P.space_eq p u 0,P.time_eq p q u v] with t hs ht
    rw [← Measure.restrict_congr_set (μ := volume) (Ioo_ae_eq_Ioc (a := 0) (b := L t))]
    have sub : volume.restrict (Ioo 0 (L t)) ≤ half := Measure.restrict_mono (fun _ hx => hx.1) le_rfl
    filter_upwards [ae_mono sub hs,ae_mono sub ht,ae_restrict_mem measurableSet_Ioo] with x hu hv hx
    unfold B pairFn
    rw [hu hx.2,hv hx.2]
    rfl
  obtain ⟨hi,ht,hz⟩ := arm_test_integral ha hw h k z
  have eq : (fun t => ∫ x in Ioc 0 (L t), armTest z η p q u v t x) =ᵐ[half]
      (fun t => ∫ x in Ioc 0 (L t), B t x) := he.mono fun _ ht => integral_congr_ae ht
  exact ⟨he.mono fun t h' => (hi t).congr h',ht.congr eq,(integral_congr_ae eq).symm.trans hz⟩

end LengthGrowth.TwoEnds

#print axioms LengthGrowth.TwoEnds.arm_test_section
#print axioms LengthGrowth.TwoEnds.arm_time_weak
