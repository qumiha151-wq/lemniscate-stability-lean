import LengthGrowth.ActualFlow.RadialMomentMargin
import LengthGrowth.ActualFlow.RadialAngleJetIdentity

noncomputable section
open Set Filter
open scoped Topology ContDiff
open LengthGrowth.ActualFlow
namespace LengthGrowth.RadialWiener

def transverseAt (D:ForwardImmersion) (t:ℝ) := ∀u,0<‖D.position t u‖ ∧
  0<radialCross (D.position t u) (deriv (D.position t) u)

theorem open_transverse_times (D:ForwardImmersion) : IsOpen {t:ℝ|transverseAt D (max t 0)} := by
  let X:=fun t=>D.position (max t 0)
  let V:=fun t=>deriv (X t)
  have clip : Continuous (fun z:ℝ×ℝ=>(max z.1 0,z.2)) := (continuous_fst.max continuous_const).prodMk continuous_snd
  have maps (z:ℝ×ℝ) : (max z.1 0,z.2)∈Ici 0 ×ˢ (univ:Set ℝ) := ⟨le_max_right z.1 (0:ℝ),mem_univ _⟩
  have x0 : ContinuousOn (fun z:ℝ×ℝ=>D.position z.1 z.2) (Ici 0 ×ˢ (univ:Set ℝ)) := by
    simpa only [iteratedDeriv_zero] using D.spatial_jets_continuous 0 (by decide)
  have v0 : ContinuousOn (fun z:ℝ×ℝ=>deriv (D.position z.1) z.2) (Ici 0 ×ˢ (univ:Set ℝ)) := by
    simpa only [iteratedDeriv_one] using D.spatial_jets_continuous 1 (by decide)
  have cx : Continuous (Function.uncurry X) := x0.comp_continuous (f:=fun z:ℝ×ℝ=>(max z.1 0,z.2)) clip maps
  have cv : Continuous (Function.uncurry V) := v0.comp_continuous (f:=fun z:ℝ×ℝ=>(max z.1 0,z.2)) clip maps
  have periodic t : Function.Periodic (X t) D.period := D.periodic _ (le_max_right ..)
  have vp t : Function.Periodic (V t) D.period := actual_deriv_periodic (periodic t)
    ((D.position_slice_smooth (le_max_right t 0)).differentiable (by simp))
  apply isOpen_iff_mem_nhds.mpr
  intro t good
  obtain ⟨U,uo,zt,win⟩:=endpoint_window (X:=X) (V:=V) D.period_pos isOpen_univ (mem_univ t)
    (fun _=>cx.continuousAt) (fun _=>cv.continuousAt) (fun w _=>periodic w) (fun w _=>vp w) good
  filter_upwards [uo.mem_nhds zt] with w hw
  intro u
  have pos:=win w hw w hw u
  exact ⟨by simpa using pos.1,pos.2⟩

theorem no_first_exit {S:Set ℝ} (so:IsOpen S) (s0:(0:ℝ)∈S)
    (extend:∀t:ℝ,0<t→ Ico 0 t⊆S → t∈S) : Ici 0⊆S := by
  intro t ht
  by_contra outside
  let B:=Icc 0 t ∩ Sᶜ
  have compact:IsCompact B:=isCompact_Icc.inter_right so.isClosed_compl
  obtain ⟨v,least⟩:=compact.exists_isLeast ⟨t,⟨ht,le_rfl⟩,outside⟩
  have vp:0<v:=lt_of_le_of_ne least.1.1.1 (fun e=>least.1.2 (e ▸ s0))
  apply least.1.2
  apply extend v vp
  intro w hw
  by_contra exc
  have wb:w∈B:=⟨⟨hw.1,hw.2.le.trans least.1.1.2⟩,exc⟩
  exact hw.2.not_ge (least.2 wb)

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.no_first_exit
