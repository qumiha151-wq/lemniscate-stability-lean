import LengthGrowth.ActualFlow.PhysicalIndexPartition

noncomputable section
open Set MeasureTheory Finset
namespace LengthGrowth.ActualFlow.RectangularSpectrum

private theorem split_cells {cost : ℝ → ℝ → ℝ} {limit L a : ℝ} {cells : List (ℝ × ℝ)}
    (P : ThresholdPartition cost limit L a cells) :
    ∃pre x,cells=pre++[(x,L)] ∧ x≤L ∧ ∀p∈pre,p.1<p.2 ∧ cost p.1 p.2=limit := by
  induction P with
  | @last a le _ => exact ⟨[],a,rfl,le,by simp⟩
  | @step a b tail lt eq rest ih =>
    obtain ⟨pre,x,rep,le,all⟩:=ih
    refine ⟨(a,b)::pre,x,by rw [rep];rfl,le,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl|member
    · exact ⟨lt,eq⟩
    · exact all p member

private theorem sum_physical_mass {cost : ℝ → ℝ → ℝ} {limit L a : ℝ} {cells : List (ℝ × ℝ)}
    (P : ThresholdPartition cost limit L a cells) {g : ℝ → ℝ} (cg : Continuous g) :
    (cells.map (fun p=>∫s in p.1..p.2,g s)).sum = ∫s in a..L,g s := by
  induction P with
  | last => simp
  | step _ _ _ ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    exact intervalIntegral.integral_add_adjacent_intervals (cg.intervalIntegrable _ _) (cg.intervalIntegrable _ _)

private theorem fin_sum_eq {α : Type*} (l : List α) (g : α → ℝ) :
    (∑i : Fin l.length,g (l.get i))=(l.map g).sum := by
  rw [←Fin.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map l g)

theorem cell_count_physical (c : ClosedFrenetCurve) {cells}
    (P : ThresholdPartition (cellCost c) (1/4096) c.period 0 cells) :
    (cells.length:ℝ)≤1+c.period^(1/2:ℝ)*(8192*(2*c.energy))^(1/2:ℝ)
      +c.period^(5/6:ℝ)*(8192*c.dissipation)^(1/6:ℝ) := by
  obtain ⟨pre,x,rep,xL,full⟩:=split_cells P
  let h (p : ℝ×ℝ):=p.2-p.1
  let m (g : ℝ → ℝ) (p : ℝ×ℝ):=∫s in p.1..p.2,8192*(g s)^2
  have all (i : Fin pre.length) := full _ (pre.get_mem i)
  have h0 (i : Fin pre.length) : 0≤h (pre.get i):=sub_nonneg.mpr (all i).1.le
  have m0 (g) (i : Fin pre.length) : 0≤m g (pre.get i):=
    intervalIntegral.integral_nonneg_of_forall (all i).1.le (fun s=> by positivity)
  have charge (i : Fin pre.length) : 1≤h (pre.get i)*m c.curvature (pre.get i) ∨
      1≤(h (pre.get i))^5*m c.force (pre.get i) := by
    have eq:= (all i).2
    dsimp [m,h,cellCost] at eq ⊢
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    by_contra bad
    push Not at bad
    linarith only [bad.1,bad.2,eq]
  have holder:=full_cells_le univ _ _ _ h0 (m0 c.curvature) (m0 c.force) (fun i _=>charge i)
  simp only [card_univ,Fintype.card_fin,fin_sum_eq] at holder
  have sumh:=threshold_partition_telescope P (fun t=>t)
  change (cells.map h).sum = c.period-0 at sumh
  rw [rep] at sumh
  simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero,sub_zero] at sumh
  have lh : (pre.map h).sum≤c.period := by dsimp [h] at sumh ⊢; linarith
  have lm (g : ℝ → ℝ) (cg : Continuous g) :
      (pre.map (m g)).sum≤8192*(∫s in 0..c.period,g s^2) := by
    have eq:=sum_physical_mass P ((cg.pow 2).const_mul 8192)
    change (cells.map (m g)).sum=∫s in 0..c.period,8192*g s^2 at eq
    rw [rep,intervalIntegral.integral_const_mul] at eq
    simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero] at eq
    have last : 0≤m g (x,c.period) := intervalIntegral.integral_nonneg_of_forall xL (fun s=>by positivity)
    linarith
  have totals (g) : 0≤(pre.map (m g)).sum := by rw [←fin_sum_eq];exact sum_nonneg (fun i _=>m0 g i)
  have htot : 0≤(pre.map h).sum := by rw [←fin_sum_eq];exact sum_nonneg (fun i _=>h0 i)
  have curvature:=lm _ c.curvature_continuous
  rw [show (∫s in 0..c.period,c.curvature s^2)=2*c.energy by dsimp [ClosedFrenetCurve.energy];ring] at curvature
  have force : (pre.map (m c.force)).sum≤8192*c.dissipation := lm _ c.force_continuous
  have left := mul_le_mul (Real.rpow_le_rpow htot lh (by norm_num : (0:ℝ)≤1/2))
    (Real.rpow_le_rpow (totals _) curvature (by norm_num : (0:ℝ)≤1/2))
    (Real.rpow_nonneg (totals _) _) (Real.rpow_nonneg c.period_pos.le _)
  have right := mul_le_mul (Real.rpow_le_rpow htot lh (by norm_num : (0:ℝ)≤5/6))
    (Real.rpow_le_rpow (totals _) force (by norm_num : (0:ℝ)≤1/6))
    (Real.rpow_nonneg (totals _) _) (Real.rpow_nonneg c.period_pos.le _)
  rw [rep]
  simp only [List.length_append,List.length_cons,List.length_nil,zero_add,Nat.cast_add,Nat.cast_one]
  linarith only [holder.trans (add_le_add left right)]

/-- The parameter space may be any real vector space carrying a linear family
of twice differentiable periodic normal fields with strictly negative graph Hessian. -/
theorem closed_graph_negative_rank {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : ClosedFrenetCurve) (v j : V →ₗ[ℝ] (ℝ → ℝ)) (q : V → ℝ → ℝ)
    (dv : ∀w t,HasDerivAt (v w) (j w t) t) (dj : ∀w t,HasDerivAt (j w) (q w t) t)
    (cq : ∀w,Continuous (q w)) (pv : ∀w,Function.Periodic (v w) c.period)
    (pj : ∀w,Function.Periodic (j w) c.period)
    (neg : ∀w:V,w≠0 → (∫t in 0..c.period,graphHessianAt c (v w) t)<0) :
    (Module.finrank ℝ V:ℝ)≤2 + 2*(c.period^(1/2:ℝ)*(8192*(2*c.energy))^(1/2:ℝ))
      +2*(c.period^(5/6:ℝ)*(8192*c.dissipation)^(1/6:ℝ)) := by
  obtain ⟨cells,P⟩:=closed_curve_partition c
  let J : V →ₗ[ℝ] (Fin cells.length × Fin 2 → ℝ) := LinearMap.pi (fun p=>
    if p.2=0 then (LinearMap.proj (cells.get p.1).1).comp v else (LinearMap.proj (cells.get p.1).1).comp j)
  have trivial (w : V) (zero : J w=0) : w=0 := by
    by_contra ne
    apply (neg w ne).not_ge
    apply partition_graph_hessian_nonneg c P (dv w) (dj w) (cq w) (pv w) (pj w)
    intro p hp
    obtain ⟨i,ie⟩:=List.mem_iff_get.mp hp
    subst p
    exact ⟨by simpa [J] using congrFun zero (i,0),by simpa [J] using congrFun zero (i,1)⟩
  have inj : Function.Injective J:=by
    intro w z eq
    exact sub_eq_zero.mp (trivial (w-z) (by rw [map_sub,eq,sub_self]))
  have bd : Module.finrank ℝ V≤2*cells.length := by
    simpa [Module.finrank_pi,Nat.mul_comm] using J.finrank_le_finrank_of_injective inj
  have rr : (Module.finrank ℝ V:ℝ)≤2*(cells.length:ℝ) := by exact_mod_cast bd
  linarith only [rr,cell_count_physical c P]

end LengthGrowth.ActualFlow.RectangularSpectrum
#print axioms LengthGrowth.ActualFlow.RectangularSpectrum.closed_graph_negative_rank
