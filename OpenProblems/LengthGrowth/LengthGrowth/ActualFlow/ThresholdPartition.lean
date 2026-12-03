import LengthGrowth.ActualFlow.IndexPartition

noncomputable section
open Set
namespace LengthGrowth.ActualFlow.RectangularSpectrum

/-- A left-to-right partition, with threshold equality on every interior cell
and a final cell whose mass may be smaller. -/
inductive ThresholdPartition (cost : ℝ → ℝ → ℝ) (limit L : ℝ) :
    ℝ → List (ℝ × ℝ) → Prop
  | last {a} (le : a≤L) (small : cost a L≤limit) :
      ThresholdPartition cost limit L a [(a,L)]
  | step {a b tail} (lt : a<b) (full : cost a b=limit)
      (rest : ThresholdPartition cost limit L b tail) :
      ThresholdPartition cost limit L a ((a,b)::tail)

theorem threshold_partition_exists {cost : ℝ → ℝ → ℝ} {limit L η : ℝ}
    (L0 : 0≤L) (e0 : 0<η)
    (c : ∀a∈Icc 0 L, ContinuousOn (cost a) (Icc a L))
    (start : ∀a∈Icc 0 L,cost a a≤limit)
    (width : ∀a∈Icc 0 L,∀b∈Icc a L,cost a b=limit → η≤b-a) :
    ∃parts,ThresholdPartition cost limit L 0 parts := by
  have go (n : ℕ) : ∀a∈Icc 0 L,L-a≤(n:ℝ)*η →
      ∃parts,ThresholdPartition cost limit L a parts := by
    induction n with
    | zero =>
      intro a ha h
      have eq : a=L := by simp at h;linarith [ha.2]
      subst a
      exact ⟨_,.last le_rfl (start _ ha)⟩
    | succ n ih =>
      intro a ha room
      by_cases low : cost a L≤limit
      · exact ⟨_,.last ha.2 low⟩
      obtain ⟨b,hb,mass⟩:=intermediate_value_Icc ha.2 (c _ ha)
        (show limit∈Icc (cost a a) (cost a L) from ⟨start _ ha,le_of_not_ge low⟩)
      have gap:=width _ ha _ hb mass
      obtain ⟨tail,ht⟩:=ih b ⟨ha.1.trans hb.1,hb.2⟩ (by
        push_cast at room
        linarith)
      exact ⟨_,.step (by linarith) mass ht⟩
  obtain ⟨n,hn⟩:=exists_nat_gt (L/η)
  exact go n 0 ⟨le_rfl,L0⟩ (by rw [sub_zero];exact ((div_lt_iff₀ e0).mp hn).le)

theorem threshold_partition_telescope {cost : ℝ → ℝ → ℝ} {limit L a : ℝ}
    {cells : List (ℝ × ℝ)} (part : ThresholdPartition cost limit L a cells)
    (mass : ℝ → ℝ) :
    (cells.map (fun p=>mass p.2-mass p.1)).sum=mass L-mass a := by
  induction part with
  | last => simp
  | step _ _ _ ih => simp only [List.map_cons,List.sum_cons,ih];ring

end LengthGrowth.ActualFlow.RectangularSpectrum
#print axioms LengthGrowth.ActualFlow.RectangularSpectrum.threshold_partition_exists
#print axioms LengthGrowth.ActualFlow.RectangularSpectrum.threshold_partition_telescope
