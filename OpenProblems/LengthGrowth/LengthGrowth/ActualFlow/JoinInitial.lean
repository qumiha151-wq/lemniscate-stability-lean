import LengthGrowth.ActualFlow.JoinInverse

/-! Initial and positive-time traces as real-linear operators on the
forcing space. Extend the time argument by its positive part. -/

noncomputable section
open MeasureTheory Set Filter
namespace LengthGrowth.RotatingFront.Rows.Join

set_option maxHeartbeats 750000

variable {C : ℝ}

/-- The a.e. trace on positive time determines the continuous representative
even at the initial time. -/
theorem trace_unique {X : Type} [TopologicalSpace X] [T2Space X] {u v : ℝ → X}
    (hu : Continuous u) (hv : Continuous v) (h : u =ᵐ[half] v)
    {t : ℝ} (ht : 0 ≤ t) : u t = v t := by
  have he := Measure.eqOn_open_of_ae_eq h isOpen_Ioi hu.continuousOn hv.continuousOn
  exact he.of_subset_closure (s := Ioi 0) (t := Ici 0) hu.continuousOn hv.continuousOn
    Ioi_subset_Ici_self (by rw [closure_Ioi]) ht

theorem Estimate.norm {Y : Fields} (h : Estimate Y C) : ‖Y‖ ≤ C := by
  obtain ⟨U,_,_,hb⟩ := h
  rw [Prod.norm_def]
  have h₀ (i : Fin 5) : ‖Y.1 i‖ + ‖Y.2‖ ≤ C :=
    le_trans (le_add_of_nonneg_right (norm_nonneg _)) (hb 0 i)
  have h₂ : ‖Y.2‖ ≤ C := le_trans (le_add_of_nonneg_left (norm_nonneg _)) (h₀ 0)
  refine max_le ((pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h₂)).mpr fun i => ?_) h₂
  exact le_trans (le_add_of_nonneg_right (norm_nonneg _)) (h₀ i)

theorem estimate_norm (hC : 0 < C) (S : Forcing →L[ℝ] Fields)
    (he : ∀ g, Estimate (S g) (C * ‖g‖)) : ‖S‖ ≤ C :=
  S.opNorm_le_bound hC.le fun g => (he g).norm

theorem trace_maps (hC : 0 < C) (S : Forcing →L[ℝ] Fields)
    (he : ∀ g, Estimate (S g) (C * ‖g‖)) :
    ∃ U : ℝ → Forcing →L[ℝ] (Fin 3 → H), (∀ t, ‖U t‖ ≤ C) ∧
      ∀ g, Continuous (fun t => U t g) ∧
        (∀ᵐ t ∂half, ∀ i : Fin 3,
          U t g i = (S g).1 (Fin.castLE (by decide : 3 ≤ 5) i) t) := by
  unfold Estimate at he
  choose W hc ha hb using he
  let T (t : ℝ) : Forcing →ₗ[ℝ] (Fin 3 → H) := {
    toFun := fun g => W g (max t 0)
    map_add' := by
      intro f g
      refine trace_unique (hc (f+g)) ((hc f).add (hc g)) ?_ (le_max_right t 0)
      filter_upwards [ha (f+g),ha f,ha g,
        ae_all_iff.mpr fun i : Fin 5 => Lp.coeFn_add ((S f).1 i) ((S g).1 i)]
        with s hs hf hg he
      funext i
      rw [Pi.add_apply,Pi.add_apply,hs i,hf i,hg i,map_add,Prod.fst_add,Pi.add_apply,
        he,Pi.add_apply]
    map_smul' := by
      intro r f
      change W (r • f) (max t 0) = r • W f (max t 0)
      refine trace_unique (hc (r • f)) ((continuous_const (y:=r)).smul (hc f))
        ?_ (le_max_right t 0)
      filter_upwards [ha (r • f),ha f,
        ae_all_iff.mpr fun i : Fin 5 => Lp.coeFn_smul r ((S f).1 i)]
        with s hs hf he
      funext i
      change W (r • f) s i = r • W f s i
      rw [hs i,hf i,map_smul]
      exact he (Fin.castLE (by decide : 3 ≤ 5) i) }
  have hn (t : ℝ) (g : Forcing) : ‖T t g‖ ≤ C * ‖g‖ :=
    le_trans (le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _)))
      (hb g (max t 0) 0)
  refine ⟨fun t => (T t).mkContinuous C (hn t),
    fun t => (T t).mkContinuous_norm_le hC.le (hn t), fun g => ?_⟩
  refine ⟨(hc g).comp (continuous_id.max continuous_const),?_⟩
  filter_upwards [ha g, half_pos] with t ht hp
  intro i
  change W g (max t 0) i = _
  rw [max_eq_left hp.le,ht i]

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.estimate_norm
#print axioms LengthGrowth.RotatingFront.Rows.Join.trace_maps
