import LengthGrowth.ActualFlow.RowsPrimitive
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows

set_option maxHeartbeats 700000

abbrev Jet := Fin 5 → H

def Compatible (d : Jet) : Prop :=
  ∀ i : Fin 4, rep (d i.castSucc) (d i.succ) =ᵐ[half] ⇑(d i.castSucc)

def boundary (d : Jet) (i : Fin 4) : ℂ := rep (d i.castSucc) (d i.succ) 0

theorem half_pos : ∀ᵐ s ∂half, 0 < s := ae_restrict_mem measurableSet_Ioi

theorem rep_zero (s : ℝ) (hs : 0 ≤ s) : rep 0 0 s = 0 := by
  simpa using rep_smul 0 0 0 s hs

/-- The closed graph realization of H⁴ on the half-line with traces 0 and 2 zero. -/
def domain : Submodule ℂ Jet where
  carrier := {d | Compatible d ∧ boundary d 0 = 0 ∧ boundary d 2 = 0}
  zero_mem' := by
    refine ⟨fun i => ?_,rep_zero 0 le_rfl,rep_zero 0 le_rfl⟩
    change rep 0 0 =ᵐ[half] ⇑(0 : H)
    filter_upwards [half_pos,Lp.coeFn_zero ℂ 2 half] with s hs hz
    exact (rep_zero s hs.le).trans hz.symm
  add_mem' := by
    intro a b ha hb
    have h (i : Fin 4) : boundary (a+b) i = boundary a i + boundary b i :=
      rep_add _ _ _ _ 0 le_rfl
    refine ⟨fun i => ?_,by rw [h,ha.2.1,hb.2.1,add_zero],by rw [h,ha.2.2,hb.2.2,add_zero]⟩
    filter_upwards [half_pos,ha.1 i,hb.1 i,Lp.coeFn_add (a i.castSucc) (b i.castSucc)]
      with s hs ea eb es
    simp only [Pi.add_apply,rep_add _ _ _ _ s hs.le,ea,eb,es]
  smul_mem' := by
    intro c a ha
    have h (i : Fin 4) : boundary (c • a) i = c * boundary a i :=
      rep_smul c _ _ 0 le_rfl
    refine ⟨fun i => ?_,by rw [h,ha.2.1,mul_zero],by rw [h,ha.2.2,mul_zero]⟩
    filter_upwards [half_pos,ha.1 i,Lp.coeFn_smul c (a i.castSucc)] with s hs ea es
    simp only [Pi.smul_apply,rep_smul c _ _ s hs.le,ea,es,smul_eq_mul]

theorem domain_closed : IsClosed (domain : Set Jet) := by
  apply IsSeqClosed.isClosed
  intro d a hd ha
  change ∀ n, Compatible (d n) ∧ boundary (d n) 0 = 0 ∧ boundary (d n) 2 = 0 at hd
  have ct := tendsto_pi_nhds.mp ha
  have cr (i : Fin 4) (s : ℝ) (hs : 0 ≤ s) :
      Tendsto (fun n => rep (d n i.castSucc) (d n i.succ) s) atTop
        (𝓝 (rep (a i.castSucc) (a i.succ) s)) :=
    ((rep_cont s hs).tendsto _).comp ((ct i.castSucc).prodMk_nhds (ct i.succ))
  have cb (i : Fin 4) (hi : ∀ n, boundary (d n) i = 0) : boundary a i = 0 :=
    tendsto_nhds_unique (cr i 0 le_rfl) (tendsto_const_nhds.congr' (Eventually.of_forall
      fun n => (hi n).symm))
  refine ⟨fun i => ?_,cb 0 fun n => (hd n).2.1,cb 2 fun n => (hd n).2.2⟩
  obtain ⟨φ,hφ,hφae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (ct i.castSucc)).exists_seq_tendsto_ae
  filter_upwards [hφae,half_pos,ae_all_iff.mpr fun n => (hd n).1 i] with s hl hs he
  exact tendsto_nhds_unique (((cr i s hs.le).comp hφ.tendsto_atTop).congr'
    (Eventually.of_forall fun n => he (φ n))) hl

abbrev D := ↥domain

instance : CompleteSpace D := domain_closed.completeSpace_coe

def coordL (i : Fin 5) : D →L[ℂ] H :=
  (ContinuousLinearMap.proj i).comp domain.subtypeL

theorem coord_norm (d : D) (i : Fin 5) : ‖d.val i‖ ≤ ‖d‖ :=
  norm_le_pi_norm d.val i

end LengthGrowth.RotatingFront.Rows

#print axioms LengthGrowth.RotatingFront.Rows.domain_closed
