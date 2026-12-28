import LengthGrowth.LongChords.ZeroAction

/-! # Endpoint limits and the measurable canonical position -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace LengthGrowth.LongChords.Recovery.Material.Zero

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {n j : ℝ → ℝ} {F G U W H : ℝ → ℝ → ℝ} {D₀ : Set ℝ}

variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {z₁ : Cohort ps c} {J : Projection}
open Angular

variable {X Y : ℕ → ℝ → ℝ → ℝ} {j₁ : ℕ → ℕ} {σ ξ₀ : ℕ → ℝ}

variable {X₀ Y₀ : ℕ → ℝ → ℝ}

def limitScore (k d : ℝ) (μ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (s) :=
  value k d (μ s) (canon Y₁ s) (canon Y₂ s)

theorem total_pass {p : Filter ℕ} {V : ℕ → ℝ → ℝ} (c : ∀ n,Continuous (V n))
    (z : ∀ n x,|V n x|≤B)
    (w : ∀ᵐ x : ℝ,Tendsto (fun n => V n x) p (𝓝 (f x))) [p.IsCountablyGenerated] :
    Tendsto (fun n => total (V n)) p (𝓝 (total f)) := by
  simp only [total,intervalIntegral.integral_of_le zero_le_one]
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    (Eventually.of_forall fun n => (c n).aestronglyMeasurable)
    (Eventually.of_forall fun n =>
      Eventually.of_forall fun x => by rw [Real.norm_eq_abs];exact z _ _)
    (integrableOn_const measure_Ioc_lt_top.ne) (ae_restrict_of_ae w)

theorem value_limit (l : 0<k) (i : 0<h) (u : 0<m) (r : Tendsto ξ₀ atTop (𝓝 m))
    (p : ∀ᵐ x : ℝ,Tendsto (fun n => X₀ n x) atTop (𝓝 (f x)) ∧
      Tendsto (fun n => Y₀ n x) atTop (𝓝 (g x)))
    (j : ∀ n,Continuous (X₀ n)) (w : ∀ n,Continuous (Y₀ n)) (d) :
    Tendsto (fun n => value k d (ξ₀ n) (X₀ n) (Y₀ n) h) atTop (𝓝 (value k d m f g h)) := by
  apply r.mul
  apply total_pass (fun n => cedge l (j n) (w n) d (ξ₀ n) h) (B:=1/k)
  · intro n x
    rw [edge,phi,abs_of_nonneg (val_bounds l _).1]
    exact (val_bounds l _).2
  filter_upwards [ae_rate i u r (p.mono fun _ z => z.1),
    ae_rate i u r (p.mono fun _ z => z.2)] with x a b
  exact tphi l a b d

theorem score_limit (l : 0<k) (i : 0<h) (a : Limit z₁ τ μ Y₁ Y₂)
    (v : s∈unitSeg) (d) :
    Tendsto (fun n => Finite.energy z₁ k d n s h) atTop
      (𝓝 (limitScore k d μ Y₁ Y₂ s h)) := by
  apply subseq_limit
  intro j r
  obtain ⟨u,y,q⟩ := together a.fst a.snd r v (σ:=fun _ => s) (fun _ => v) tendsto_const_nhds
  have t := finite_mass a (r.comp y.tendsto_atTop) v (σ:=fun _ => s) (fun _ => v) tendsto_const_nhds
  exact ⟨u,value_limit l i (a.pos v) t q
    (fun n => continuousOn_univ.mp (slice_ct (position_ct z₁ first _) v))
    (fun n => continuousOn_univ.mp (slice_ct (position_ct z₁ Geometry.second _) v)) d⟩

theorem score_cap (z₂ : Cohort ps c) (l : 0<k) (v : s∈unitSeg) (d n h) :
    |Finite.energy z₂ k d n s h|≤limitSize c M*(1/k) := by
  let u := Angular.frameAt z₂ first n s v
  have i := u.upper
  rw [Finite.energy,score,value,abs_mul,abs_of_pos (mass_pos _ _)]
  refine mul_le_mul i ?_ (abs_nonneg _) u.nonneg
  exact clock_bound (t:=0) (s:=1) ⟨le_rfl,zero_le_one,le_rfl⟩ (fun _ _ => by
    rw [edge,phi,abs_of_nonneg (val_bounds l _).1];exact (val_bounds l _).2)

theorem score_band (l : 0<k) (v : s∈unitSeg) (r₀ : Band a b) (y : Limit z₁ τ μ Y₁ Y₂) (d) :
    Tendsto (fun n => logInt a b (Finite.energy z₁ k d n s)) atTop
      (𝓝 (logInt a b (limitScore k d μ Y₁ Y₂ s))) :=
  r₀.pass (fun n => slice_ct ((actual_run z₁ n).scores l d) v)
    (fun n h _ => score_cap z₁ l v d n h) (fun _ i => score_limit l i y v d)
end Cap

end

/-! ## Joint measurability of the canonical position via one-sided slopes -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open PhaseLimit Planar Average
variable {δ θ β ρ u₀ v₀ B : ℝ} {f g F₀ F₁ F₂ P₁ P₂ : ℝ → ℝ}

namespace Cap

variable {w : ℝ} {V Z L R₁ : ℝ → ℝ}

variable {n j : ℝ → ℝ} {F G U W H : ℝ → ℝ → ℝ} {D₀ : Set ℝ}

variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {z₁ : Cohort ps c} {J : Projection}
open Angular

variable {X Y : ℕ → ℝ → ℝ → ℝ} {j₁ : ℕ → ℕ} {σ ξ₀ : ℕ → ℝ}

open Function (rightLim)
theorem right_slope (a : BV A B f) (x) :
    Tendsto (fun h => (prim (rightLim f) (x+h)-prim (rightLim f) x)/h)
      (𝓝[>] 0) (𝓝 (rightLim f x)) := by
  have i := a.version
  have y := right_eq i a (ae_restrict_of_ae a.version_ae)
  have p : ContinuousWithinAt (rightLim f) (Ioi x) x := by
    change Tendsto (rightLim f) (𝓝[>] x) (𝓝 (rightLim f x))
    simpa only [y] using i.right x
  have j : HasDerivWithinAt (prim (rightLim f)) (rightLim f x) (Ici x) x :=
    intervalIntegral.integral_hasDerivWithinAt_right (i.integrable 0 x)
      i.measurable.aestronglyMeasurable.stronglyMeasurableAtFilter p
  have z := hasDerivWithinAt_iff_tendsto_slope.mp j
  rw [show Ici x \ {x}=Ioi x by ext;simp [lt_iff_le_and_ne]] at z
  simpa only [slope_def_field,Function.comp_def,add_sub_cancel_left] using
    (z.comp (translate_right x))

theorem trace_prim (a : Trace A B X F) (i : s∈unitSeg) (x : ℝ) :
    Tendsto (fun n => prim (X n s) x) atTop (𝓝 (prim (canon F s) x)) := by
  apply subseq_limit
  intro j r
  obtain ⟨k,_,v⟩ := observed a r i (σ:=fun _ => s) (fun _ => i) tendsto_const_nhds
  refine ⟨k,intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F:=fun n => X (j (k n)) s) (fun _ => B)
    (Eventually.of_forall fun n => (a.finite _ _ i).measurable.aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun y _ => ?_)
    intervalIntegrable_const ?_⟩
  · rw [Real.norm_eq_abs];exact (a.finite _ _ i).bound _
  exact v.mono fun _ z _ => z

theorem trace_meas (a : Trace A B X F)
    (v : ∀ n,ContinuousOn (Function.uncurry (X n)) (unitSeg ×ˢ univ)) :
    Measurable (fun z : ℝ × ℝ => canon F (trim z.1) z.2) := by
  let P (z : ℝ × ℝ) := prim (canon F (trim z.1)) z.2
  have q : Measurable P := by
    apply measurable_of_tendsto_metrizable (f:=fun n (z : ℝ × ℝ) => prim (X n (trim z.1)) z.2)
      _ (tendsto_pi_nhds.mpr fun z => trace_prim a (trim_mem _) _)
    intro n
    have r : Continuous (Function.uncurry (fun z : ℝ × ℝ => X n (trim z.1))) :=
      (v n).comp_continuous ((trim_ct.comp continuous_fst.fst).prodMk continuous_snd)
        (fun _ => ⟨trim_mem _,trivial⟩)
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ:=volume) (a₀:=0) r continuous_snd).measurable
  apply measurable_of_tendsto_metrizable' (𝓝[>] (0:ℝ))
    (f:=fun h (z : ℝ × ℝ) => (P (z.1,z.2+h)-P z)/h)
  · exact fun h => ((q.comp (measurable_fst.prodMk (measurable_snd.add_const h))).sub q).div_const _
  exact tendsto_pi_nhds.mpr fun z => right_slope (a.bv _ (trim_mem _)) _
end Cap

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.score_band
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.score_limit
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.trace_meas
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Cap.right_slope
