import LengthGrowth.ActualFlow.RowsModes
import LengthGrowth.ActualFlow.RowsHilbert
import LengthGrowth.ActualFlow.RowsReal

/-! The even-reflection graph on a half-line. The two odd traces vanish
at the reflected endpoint. The coordinates use the original jet norm. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Edge

set_option maxHeartbeats 700000

def evenDomain : Submodule ℂ Jet where
  carrier := {d | Compatible d ∧ boundary d 1 = 0 ∧ boundary d 3 = 0}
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

theorem even_closed : IsClosed (evenDomain : Set Jet) := by
  apply IsSeqClosed.isClosed
  intro d a hd ha
  change ∀ n, Compatible (d n) ∧ boundary (d n) 1 = 0 ∧ boundary (d n) 3 = 0 at hd
  have ct := tendsto_pi_nhds.mp ha
  have cr (i : Fin 4) (s : ℝ) (hs : 0 ≤ s) :
      Tendsto (fun n => rep (d n i.castSucc) (d n i.succ) s) atTop
        (𝓝 (rep (a i.castSucc) (a i.succ) s)) :=
    ((rep_cont s hs).tendsto _).comp ((ct i.castSucc).prodMk_nhds (ct i.succ))
  have cb (i : Fin 4) (hi : ∀ n, boundary (d n) i = 0) : boundary a i = 0 :=
    tendsto_nhds_unique (cr i 0 le_rfl) (tendsto_const_nhds.congr' (Eventually.of_forall
      fun n => (hi n).symm))
  refine ⟨fun i => ?_,cb 1 fun n => (hd n).2.1,cb 3 fun n => (hd n).2.2⟩
  obtain ⟨φ,hφ,hφae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (ct i.castSucc)).exists_seq_tendsto_ae
  filter_upwards [hφae,half_pos,ae_all_iff.mpr fun n => (hd n).1 i] with s hl hs he
  exact tendsto_nhds_unique (((cr i s hs.le).comp hφ.tendsto_atTop).congr'
    (Eventually.of_forall fun n => he (φ n))) hl

abbrev E := ↥evenDomain

instance : CompleteSpace E := even_closed.completeSpace_coe

def coord (i : Fin 5) : E →L[ℂ] H :=
  (ContinuousLinearMap.proj i).comp evenDomain.subtypeL

theorem coord_bound (d : E) (i : Fin 5) : ‖d.val i‖ ≤ ‖d‖ :=
  norm_le_pi_norm d.val i

def evenA : E →L[ℂ] H :=
  -(coord 4) - (5/2:ℂ) • coord 2 - (2:ℂ) • coord 0

def op (z : ℂ) : E →L[ℂ] H := z • coord 0 - evenA

#print axioms even_closed
#print axioms coord
#print axioms evenA
#print axioms op

end LengthGrowth.RotatingFront.Rows.Edge
