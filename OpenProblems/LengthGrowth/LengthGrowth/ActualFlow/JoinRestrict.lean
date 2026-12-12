import LengthGrowth.ActualFlow.EdgeFull

/-! Restrict the whole-line time equation to the positive time interval
and read each of the five spatial jet components there. -/

noncomputable section
open MeasureTheory Set Filter
namespace LengthGrowth.RotatingFront.Rows.Join

private def pos (q : Time H) : Forcing := ((Lp.memLp q).restrict (Ioi 0)).toLp _

private theorem pos_ae (q : Time H) : ⇑(pos q) =ᵐ[half] ⇑q := MemLp.coeFn_toLp _

private theorem pos_bound (q : Time H) : ‖pos q‖ ≤ ‖q‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (pos_ae q), Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp q).2.ne (eLpNorm_restrict_le _ _ _ _)

def restrictTime : Time H →L[ℂ] Forcing :=
  let A : Time H →ₗ[ℂ] Forcing := {
    toFun := pos
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [pos_ae (f+g), pos_ae f, pos_ae g,
        ae_restrict_of_ae (Lp.coeFn_add f g), Lp.coeFn_add (pos f) (pos g)] with x ha hf hg hs he
      rw [ha, hs, he, Pi.add_apply, Pi.add_apply, hf, hg]
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [pos_ae (c • f), pos_ae f, ae_restrict_of_ae (Lp.coeFn_smul c f),
        Lp.coeFn_smul c (pos f)] with x ha hf hs he
      rw [ha, hs, RingHom.id_apply, he, Pi.smul_apply, Pi.smul_apply, hf] }
  A.mkContinuous 1 (fun f => by rw [one_mul]; exact pos_bound f)

theorem restrictTime_bound : ‖restrictTime‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro q
  rw [one_mul]
  exact pos_bound q

theorem restrictTime_ae (q : Time H) : ⇑(restrictTime q) =ᵐ[half] ⇑q := pos_ae q

def slice (V : Submodule ℂ Jet) (i : Fin 5) : Time V →L[ℂ] Forcing :=
  restrictTime.comp ((Edge.readJet V i).compLpL 2 (volume : Measure ℝ))

theorem slice_bound (V : Submodule ℂ Jet) (i : Fin 5) : ‖slice V i‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact mul_le_one₀ restrictTime_bound (norm_nonneg _) <|
    (Edge.readJet V i).norm_compLpL_le.trans (Edge.readJet_bound _ _)

theorem slice_ae {V : Submodule ℂ Jet} (i : Fin 5) (p : Time V) :
    ⇑(slice V i p) =ᵐ[half] fun t => (p t).val i :=
  (restrictTime_ae ((Edge.readJet V i).compLp p)).trans
    (ae_restrict_of_ae ((Edge.readJet V i).coeFn_compLp p))

theorem chart_eq {V : Submodule ℂ Jet} {A : V →L[ℂ] H} {η : ℝ}
    (c : Edge.Chart A η) (g : Forcing) :
    restrictTime (c.Q g) = Edge.realLoad g + restrictTime (A.compLp (c.P g)) := by
  apply Lp.ext
  filter_upwards [restrictTime_ae (c.Q g), ae_restrict_of_ae (c.eq g).rhs,
    Lp.coeFn_add (Edge.realLoad g) (restrictTime (A.compLp (c.P g))),
    restrictTime_ae (A.compLp (c.P g)), ae_restrict_of_ae (A.coeFn_compLp (c.P g)),
    half_pos] with t hq he ha hp ht hpos
  rw [hq,he,ha,Pi.add_apply,hp,ht,Edge.data,indicator_of_mem (mem_Ioi.mpr hpos)]

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.restrictTime_bound
#print axioms LengthGrowth.RotatingFront.Rows.Join.slice_bound
#print axioms LengthGrowth.RotatingFront.Rows.Join.slice_ae
#print axioms LengthGrowth.RotatingFront.Rows.Join.chart_eq
