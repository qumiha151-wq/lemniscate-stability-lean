import LengthGrowth.ActualFlow.JoinBalance

/-! Weak differentiation in time at fixed physical x. The test is a
general C¹ function of both variables with the prescribed support. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

variable {a w η : ℝ} {A : D →L[ℂ] H} {p : Time D} {u : Time E}
  {q v : Time H} {g j : Forcing}

def WeakOn (a w η : ℝ) (F G : Forcing) : Prop :=
  ∀ z : Test a w,
    let b := pairFn η (fun t x => z.f (t,x)) z.dt F G
    (∀ᵐ t ∂half, IntegrableOn (b t) (Ioc 0 (lengthAt a w t))) ∧
    Integrable (fun t => ∫ x in Ioc 0 (lengthAt a w t), b t x) half ∧
    (∫ t, (∫ x in Ioc 0 (lengthAt a w t), b t x) ∂half) = 0

theorem test_integral (ha : 1 ≤ a) (hw : 0 ≤ w)
    (h : Response A η g p q) (k : Response evenA η j u v) (z : Test a w) :
    (∀ t, IntegrableOn (testValue z η p q u v t) (Ioc 0 (lengthAt a w t))) ∧
    Integrable (fun t => ∫ x in Ioc 0 (lengthAt a w t), testValue z η p q u v t x) half ∧
    (∫ t, (∫ x in Ioc 0 (lengthAt a w t), testValue z η p q u v t x) ∂half) = 0 := by
  obtain ⟨⟨l⟩,⟨r⟩⟩ := z.both ha hw
  obtain ⟨li,lt,lz⟩ := chart_integral h l.smooth l.support l.repr (lengthAt a w)
    z.left_far z.left_past
  obtain ⟨ri,rt,rz⟩ := chart_integral k r.smooth r.support r.repr (lengthAt a w)
    z.right_far z.right_past
  have hl (t : ℝ) : 1 ≤ lengthAt a w t :=
    ha.trans (le_add_of_nonneg_right (mul_nonneg hw (le_max_right _ _)))
  have hs (t) := test_section z η p q u v t (hl t) (li t) (ri t)
  refine ⟨fun t => (hs t).1,(lt.add rt).congr (Eventually.of_forall fun t => (hs t).2.symm),?_⟩
  simp_rw [fun t => (hs t).2]
  rw [integral_add lt rt,lz,rz,add_zero]

theorem time_weak (ha : 1 ≤ a) (hw : 0 ≤ w)
    (R : Reflect (lengthAt a w)) (d : Cuts (lengthAt a w) a w)
    (b : Localized (lengthAt a w) domain) (c : Localized (lengthAt a w) evenDomain)
    (h : Response A η g p q) (k : Response evenA η j u v) :
    WeakOn a w η (spaceField R b c p u 0) (timeField R d c p q u v) := by
  intro z
  let L := lengthAt a w
  let B := pairFn η (fun t x => z.f (t,x)) z.dt (spaceField R b c p u 0) (timeField R d c p q u v)
  have he : ∀ᵐ t ∂half, testValue z η p q u v t =ᵐ[volume.restrict (Ioc 0 (L t))] B t := by
    filter_upwards [space_formula R b c p u 0,time_formula R d c p q u v] with t hs ht
    rw [← Measure.restrict_congr_set (μ := volume) (Ioo_ae_eq_Ioc (a := 0) (b := L t))]
    have sub : volume.restrict (Ioo 0 (L t)) ≤ half := Measure.restrict_mono (fun _ hx => hx.1) le_rfl
    filter_upwards [ae_mono sub hs,ae_mono sub ht,ae_restrict_mem measurableSet_Ioo] with x hu hv hx
    unfold B pairFn
    rw [hu hx.2,hv hx.2]
    rfl
  obtain ⟨hi,ht,hz⟩ := test_integral ha hw h k z
  have eq : (fun t => ∫ x in Ioc 0 (L t), testValue z η p q u v t x) =ᵐ[half]
      (fun t => ∫ x in Ioc 0 (L t), B t x) := he.mono fun _ ht => integral_congr_ae ht
  exact ⟨he.mono fun t h' => (hi t).congr h',ht.congr eq,(integral_congr_ae eq).symm.trans hz⟩

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.time_weak
