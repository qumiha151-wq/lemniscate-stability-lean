import LengthGrowth.ActualFlow.JoinDensity
import LengthGrowth.ActualFlow.JoinTransfer
import LengthGrowth.ActualFlow.JoinTestPair

/-! Product rule against a physical test. The apparent extra term in the
reflected chart integrates to zero by one spatial integration by parts. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

open scoped ComplexConjugate
variable {a w : ℝ}

theorem balance {L : ℝ} (hL : 0 ≤ L) {f g r s d : ℝ → ℂ}
    (hf : IntegrableOn f (Ioc 0 L)) (hg : IntegrableOn g (Ioc 0 L))
    (hr : IntegrableOn r (Ioc 0 L)) (hs : IntegrableOn s (Ioc 0 L))
    (he : (∫ y in Ioc 0 L, r y) = ∫ y in Ioc 0 L, s y) (c : ℂ)
    (hd : ∀ x, d x = f x + (g (L-x) + c * (r (L-x) - s (L-x)))) :
    IntegrableOn d (Ioc 0 L) ∧
      (∫ x in Ioc 0 L, d x) = (∫ x in Ioc 0 L, f x) + ∫ y in Ioc 0 L, g y := by
  let k (y : ℝ) := g y + c * (r y - s y)
  have hk : IntegrableOn k (Ioc 0 L) := hg.add ((hr.sub hs).const_mul c)
  have h₀ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mpr hk
  have h₁ : IntervalIntegrable (fun x => k (L-x)) volume 0 L := by
    simpa using (h₀.comp_sub_left L).symm
  have h₂ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mp h₁
  have ek : (∫ x in Ioc 0 L, k (L-x)) = ∫ x in Ioc 0 L, k x := by
    rw [← intervalIntegral.integral_of_le hL,intervalIntegral.integral_comp_sub_left,
      sub_self,sub_zero,intervalIntegral.integral_of_le hL]
  have ed : d = fun x => f x + k (L-x) := funext hd
  rw [ed]
  refine ⟨hf.add h₂,?_⟩
  rw [integral_add hf h₂,ek]
  unfold k
  have hz : IntegrableOn (fun x => c * (r x - s x)) (Ioc 0 L) := (hr.sub hs).const_mul c
  rw [integral_add hg hz,integral_const_mul,integral_sub hr hs,
    he,sub_self,mul_zero,add_zero]

def testValue (z : Test a w) (η : ℝ)
    (p : Time D) (q : Time H) (u : Time E) (v : Time H) (t x : ℝ) : ℂ :=
  let L := lengthAt a w t
  density η (z.f (t,x)) (z.dt t x)
    (pastedJet L x (piece p t x) (piece u t (L-x)) 0)
    (pastedRate L w x (piece p t x) (piece u t (L-x)) (q t x) (v t (L-x)))

theorem test_value (z : Test a w) (η : ℝ)
    (p : Time D) (q : Time H) (u : Time E) (v : Time H) (t x : ℝ) :
    let L := lengthAt a w t
    let y := L-x
    testValue z η p q u v t x =
      pairFn η z.left z.dleft (fun r => (p r).val 0) q t x +
      (pairFn η z.right z.dright (fun r => (u r).val 0) v t y +
        (w:ℂ) * (conj (z.f (t,L-y)) * cutJet L y (piece u t y) 1 -
          conj (z.dx t (L-y)) * cutJet L y (piece u t y) 0)) := by
  simp only [testValue,pairFn,density,Test.left,Test.dleft,Test.right,Test.dright,
    pastedJet,pastedRate,reverseJet,Pi.add_apply,sub_sub_cancel,Fin.val_zero,pow_zero,
    one_mul,map_add,map_mul,Complex.conj_ofReal]
  have cz (L x : ℝ) (d : Fin 5 → ℂ) :
      cutJet L x d 0 = (cutoff L x : ℂ) * d 0 := by simp [cutJet]
  simp only [cz,piece]
  ring

theorem test_section (z : Test a w) (η : ℝ)
    (p : Time D) (q : Time H) (u : Time E) (v : Time H) (t : ℝ)
    (hL : 1 ≤ lengthAt a w t)
    (hf : IntegrableOn (pairFn η z.left z.dleft (fun r => (p r).val 0) q t)
      (Ioc 0 (lengthAt a w t)))
    (hg : IntegrableOn (pairFn η z.right z.dright (fun r => (u r).val 0) v t)
      (Ioc 0 (lengthAt a w t))) :
    let I := Ioc 0 (lengthAt a w t)
    IntegrableOn (testValue z η p q u v t) I ∧
    (∫ x in I, testValue z η p q u v t x) =
      (∫ x in I, pairFn η z.left z.dleft (fun r => (p r).val 0) q t x) +
      ∫ x in I, pairFn η z.right z.dright (fun r => (u r).val 0) v t x := by
  obtain ⟨hr,hs,he⟩ := transfer z hL (u t)
  exact balance (zero_le_one.trans hL) hf hg hr hs he (w:ℂ) (test_value z η p q u v t)

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.test_section
