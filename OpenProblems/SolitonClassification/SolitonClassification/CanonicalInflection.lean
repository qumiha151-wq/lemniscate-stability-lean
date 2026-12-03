import SolitonClassification.InflectionReturnCoordinates

noncomputable section
open Set
namespace ClosedSimilarity.InflectionSection

def maximal {a b L : ℝ} (u : PeriodicSupportProfile a b L) (s : ℝ) : Prop :=
  u.k s=0 ∧ ∀t,u.k t=0 → u.v t≤u.v s ∧
    (u.v t=u.v s → u.p t≤u.p s ∧ (u.p t=u.p s → u.q t≤u.q s))

private theorem periodic_state {a b L : ℝ} (u : PeriodicSupportProfile a b L) :
    Function.Periodic (RadialTurns.state u) L := by
  intro s
  funext i
  fin_cases i
  · exact u.periodic_k s
  · exact u.periodic_v s
  · exact u.periodic_p s
  · exact u.periodic_q s

theorem exists_maximal {a b L : ℝ} (u : PeriodicSupportProfile a b L)
    (period : 0<L) (pitchSign : 0≤b) (non : ∃x y,u.k x≠u.k y) :
    ∃s∈Ico 0 L, maximal u s ∧ 0<u.v s := by
  obtain ⟨x,kx,vx⟩:=upward u period pitchSign non
  let A:=Icc (0:ℝ) L ∩ {t | u.k t=0}
  have ac : IsCompact A := isCompact_Icc.inter_right (isClosed_eq u.continuous_k continuous_const)
  obtain ⟨r,hr,ks⟩:=(periodic_state u).exists_mem_Ico₀ period x
  have rk : u.k r=0 := (show u.k x=u.k r from congrFun ks 0).symm.trans kx
  obtain ⟨s₀,hs₀,bv⟩:=ac.exists_isMaxOn ⟨r,⟨⟨hr.1,hr.2.le⟩,rk⟩⟩ u.continuous_v.continuousOn
  let B:=A∩{t | u.v t=u.v s₀}
  have bc : IsCompact B:=ac.inter_right (isClosed_eq u.continuous_v continuous_const)
  obtain ⟨s₁,hs₁,bp⟩:=bc.exists_isMaxOn ⟨s₀,hs₀,rfl⟩ u.continuous_p.continuousOn
  let C:=B∩{t | u.p t=u.p s₁}
  have cc : IsCompact C:=bc.inter_right (isClosed_eq u.continuous_p continuous_const)
  obtain ⟨s₂,hs₂,bq⟩:=cc.exists_isMaxOn ⟨s₁,hs₁,rfl⟩ u.continuous_q.continuousOn
  obtain ⟨s,sh,eqn⟩:=(periodic_state u).exists_mem_Ico₀ period s₂
  have mv : u.v s=u.v s₀:=(show u.v s₂=u.v s from congrFun eqn 1).symm.trans hs₂.1.2
  have mp : u.p s=u.p s₁:=(show u.p s₂=u.p s from congrFun eqn 2).symm.trans hs₂.2
  have mq : u.q s₂=u.q s := congrFun eqn 3
  have m : maximal u s := by
    refine ⟨(show u.k s₂=u.k s from congrFun eqn 0).symm.trans hs₂.1.1.2,?_⟩
    intro t kt
    obtain ⟨w,wh,e⟩:=(periodic_state u).exists_mem_Ico₀ period t
    have wk : u.k w=0 := (show u.k t=u.k w from congrFun e 0).symm.trans kt
    have aw : w∈A:=⟨⟨wh.1,wh.2.le⟩,wk⟩
    have wv : u.v t=u.v w:=congrFun e 1
    have wp : u.p t=u.p w:=congrFun e 2
    have wq : u.q t=u.q w:=congrFun e 3
    refine ⟨by rw [wv,mv]; exact bv aw,?_⟩
    intro vt
    have bw : w∈B:=⟨aw,wv.symm.trans (vt.trans mv)⟩
    refine ⟨by rw [wp,mp]; exact bp bw,?_⟩
    intro pt
    rw [wq,←mq]
    exact bq ⟨bw,wp.symm.trans (pt.trans mp)⟩
  exact ⟨s,sh,m,vx.trans_le (m.2 x kx).1⟩

theorem maximal_state_unique {a b L : ℝ} (u : PeriodicSupportProfile a b L)
    {s t : ℝ} (sm : maximal u s) (tm : maximal u t) :
    RadialTurns.state u s=RadialTurns.state u t := by
  have st:=tm.2 s sm.1
  have ts:=sm.2 t tm.1
  have ev:=le_antisymm st.1 ts.1
  have ep:=le_antisymm (st.2 ev).1 (ts.2 ev.symm).1
  have eq:=le_antisymm ((st.2 ev).2 ep) ((ts.2 ev.symm).2 ep.symm)
  funext i
  fin_cases i
  · exact sm.1.trans tm.1.symm
  · exact ev
  · exact ep
  · exact eq

#print axioms exists_maximal
#print axioms maximal_state_unique
end ClosedSimilarity.InflectionSection
