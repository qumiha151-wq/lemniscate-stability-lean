import LengthGrowth.LongChords.ClockAction

/-! # A common set of differentiability times for all continuous periodic tests -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

theorem test_c1 (w : Cubic.Test) : ContDiff ℝ 1 w.value := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (w.first x).differentiableAt,?_⟩
  rw [show deriv w.value=w.d from funext fun x => (w.first x).deriv]
  exact w.cd

theorem within_unit (i : s∈Icc (0:ℝ) 1) (j : t∈Icc (0:ℝ) 1) :
    uIoc s t⊆Ioc (0:ℝ) 1 :=
  Ioc_subset_Ioc (le_min i.1 j.1) (max_le i.2 j.2)

theorem Trace.smooth_bound (a : Trace C K B m₁ ν Y U)
    (w : Cubic.Test) (k : 0≤D) (d : ∀ x∈Icc 0 1,|w.value x|≤D)
    (i : s∈Icc (0:ℝ) 1) (j : t∈Icc (0:ℝ) 1) :
    |pair w.value (Y t)-pair w.value (Y s)|≤allowance C K B*D*|t-s| := by
  obtain ⟨p,r⟩ := a.test _ (test_c1 w) w.pv
  have q (x) (h : x∈Icc 0 1) :
      IntervalIntegrable (actingAt m₁ ν Y U w.value) volume 0 x :=
    intervalIntegrable_iff.mpr ((show IntegrableOn (actingAt m₁ ν Y U w.value) (Ioc 0 1) volume from p).mono_set
      (within_unit (left_mem_Icc.mpr zero_le_one) h))
  rw [←sub_sub_sub_cancel_right _ _ (pair w.value (Y 0)),r t j,r s i,prim,prim,
    intervalIntegral.integral_interval_sub_left (q _ j) (q _ i),←Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp a.rows] with x h l
  rw [Real.norm_eq_abs]
  exact (h (within_unit i j l)).size w.cv k d

theorem Trace.increment (a : Trace C K B m₁ ν Y U)
    (h : Continuous φ) (l : Periodic φ) (k : 0≤D) (d : ∀ x∈Icc 0 1,|φ x|≤D)
    (i : s∈Icc (0:ℝ) 1) (j : t∈Icc (0:ℝ) 1) :
    |pair φ (Y t)-pair φ (Y s)|≤allowance C K B*D*|t-s| := by
  let δ (n : ℕ) := 1/((n:ℝ)+1)
  have p (n) : 0<δ n := by unfold δ;positivity
  have z : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose w y using fun n => Testing.approx_test h l (p n)
  have r (v) : Tendsto (fun n => pair (w n).value (Y v)) atTop (𝓝 (pair φ (Y v))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have u := z.mul_const (norm₁ (Y v))
    rw [zero_mul] at u
    apply squeeze_zero (fun _ => dist_nonneg) _ u
    intro n
    rw [dist_comm]
    exact pair_dist h (w n).cv (a.space v).continuous (fun x _ => y n x)
  have q := ((z.const_add D).const_mul (allowance C K B)).mul_const |t-s|
  rw [add_zero] at q
  apply le_of_tendsto_of_tendsto' ((r t).sub (r s)).abs q
  intro n
  apply a.smooth_bound (w n) (add_nonneg k (p n).le) _ i j
  intro x m
  have e := abs_sub_abs_le_abs_sub ((w n).value x) (φ x)
  rw [abs_sub_comm] at e
  linarith only [e,d x m,y n x]
end Balance
end Material
end Recovery

end

/-! ## A countable family controlling the time difference quotients -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

theorem Trace.each (a : Trace C K B m₁ ν Y U) (w : Cubic.Test) :
    ∀ᵐ t ∂clockVol,HasDerivAt (fun r => pair w.value (Y r)) (actingAt m₁ ν Y U w.value t) t := by
  obtain ⟨b,e⟩ := a.test _ (test_c1 w) w.pv
  have k := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr b
  apply (ae_restrict_iff' measurableSet_Ioc).mpr
  filter_upwards [k.ae_hasDerivAt_integral,Ioo_ae_eq_Ioc (a:=(0:ℝ)) (b:=1)] with x d l i
  have j : x∈Ioo (0:ℝ) 1 := Eq.mpr l i
  have q := (d (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self j) 0 left_mem_uIcc).add_const
    (pair w.value (Y 0))
  apply q.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds j.1 j.2] with t v
  exact (sub_eq_iff_eq_add.mp (e t v))

theorem countable_tests :
    ∃ w : ℕ → Cubic.Test,∀ φ : ℝ → ℝ,Continuous φ → Periodic φ →
      ∀ ε : ℝ,0<ε → ∃ n,∀ x∈Icc 0 1,|φ x-(w n).value x|≤ε := by
  let code (w : Cubic.Test) := field w.value
  let Z := Set.range code
  obtain ⟨w₀,_⟩ := Testing.approx_test (continuous_const (y:=(0:ℝ)))
    (show Periodic (fun _ => (0:ℝ)) from fun _ => rfl) zero_lt_one
  let _ : Nonempty Z := ⟨⟨_,w₀,rfl⟩⟩
  let d := TopologicalSpace.denseSeq Z
  choose w k using fun n => (d n).property
  refine ⟨w,?_⟩
  intro φ h l ε p
  obtain ⟨v,b⟩ := Testing.approx_test h l (half_pos p)
  obtain ⟨n,i⟩ := (TopologicalSpace.denseRange_denseSeq Z).exists_dist_lt
    ⟨code v,v,rfl⟩ (half_pos p)
  change dist (field v.value) (d n).val<ε/2 at i
  rw [←k] at i
  refine ⟨n,fun x j => ?_⟩
  have e : dist (field v.value ⟨x,j⟩) (field (w n).value ⟨x,j⟩)<ε/2 :=
    (ContinuousMap.dist_apply_le_dist (⟨x,j⟩ : Icc (0:ℝ) 1)).trans_lt i
  rw [field_eq v.cv.continuousOn,field_eq (w n).cv.continuousOn,Real.dist_eq] at e
  exact (abs_sub_le _ (v.value x) _).trans ((add_le_add (b _) e.le).trans_eq (add_halves ε))

theorem pair_sub (h : Continuous φ) (l : Continuous ψ) (i : Continuous X) :
    pair (fun x => φ x-ψ x) X=pair φ X-pair ψ X := by
  rw [Equation.flip,separate i h l,Equation.flip X,Equation.flip X]

theorem Trace.difference (a : Trace C K B m₁ ν Y U)
    (h : Continuous φ) (l : Periodic φ) (r : Continuous ψ) (p : Periodic ψ)
    (k : 0≤D) (e : ∀ x∈Icc 0 1,|φ x-ψ x|≤D)
    (i : s∈Icc (0:ℝ) 1) (j : t∈Icc (0:ℝ) 1) (n : t≠s) :
    dist (slope (fun y => pair φ (Y y)) s t) (slope (fun y => pair ψ (Y y)) s t)≤
      allowance C K B*D := by
  have v : Periodic (fun x => φ x-ψ x) := fun x => by simp only [l x,p x]
  have b := a.increment (show Continuous (fun x => φ x-ψ x) from h.sub r) v k e i j
  rw [pair_sub h r (a.space t).continuous,pair_sub h r (a.space s).continuous] at b
  rw [Real.dist_eq,slope_def_field,slope_def_field,←sub_div,abs_div,
    div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr n)),sub_sub_sub_comm]
  exact b
end Balance
end Material
end Recovery

end

/-! ## The same good time works for continuous tests depending on the chord -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}

structure AtTime (C K B : ℝ) (m₁ : ℝ → ℝ) (ν : ℝ → Field → ℝ)
    (Y U : ℝ → ℝ → ℝ) (s : ℝ) : Prop where
  inside : s∈Ioo (0:ℝ) 1
  row : Row C K B (m₁ s) (ν s) (Y s) (U s)
  diff : ∀ φ : ℝ → ℝ,Continuous φ → Periodic φ →
    HasDerivAt (fun r => pair φ (Y r)) (actingAt m₁ ν Y U φ s) s

theorem Trace.simultaneous (a : Trace C K B m₁ ν Y U) :
    ∀ᵐ t ∂clockVol,AtTime C K B m₁ ν Y U t := by
  obtain ⟨w,p⟩ := countable_tests
  have y : ∀ᵐ t ∂clockVol,t∈Ioo (0:ℝ) 1 := by
    rw [show clockVol=volume.restrict (Ioo (0:ℝ) 1) from
      (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [y,a.rows,ae_all_iff.mpr (fun n => a.each (w n))] with s j b r
  refine ⟨j,b,fun φ h l => ?_⟩
  rw [hasDerivAt_iff_tendsto_slope]
  apply Metric.tendsto_nhds.mpr
  intro ε i
  let D := allowance C K B
  let δ := ε/(2*D+1)
  have g : 0≤D := b.nonnegative
  have d : 0<δ := div_pos i (by positivity)
  obtain ⟨n,v⟩ := p φ h l _ d
  have k := hasDerivAt_iff_tendsto_slope.mp (r n)
  have e : dist (actingAt m₁ ν Y U (w n).value s) (actingAt m₁ ν Y U φ s)≤D*δ := by
    rw [dist_comm,Real.dist_eq,actingAt,actingAt,b.sub h (w n).cv]
    exact b.size (h.sub (w n).cv) d.le v
  have c : ∀ᶠ t in 𝓝[≠] s,t∈Icc (0:ℝ) 1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Icc_mem_nhds j.1 j.2)
  filter_upwards [c,self_mem_nhdsWithin,Metric.tendsto_nhds.mp k δ d] with t m z u
  have v₁ := a.difference h l (w n).cv (w n).pv d.le v (Ioo_subset_Icc_self j) m z
  apply (dist_triangle4 _ (slope (fun y => pair (w n).value (Y y)) s t)
    (actingAt m₁ ν Y U (w n).value s) _).trans_lt
  have q : D*δ+δ+D*δ=ε := by
    rw [show D*δ+δ+D*δ=δ*(2*D+1) by ring]
    exact div_mul_cancel₀ _ (by positivity)
  exact (add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt v₁ u) e).trans_eq q

theorem Trace.vary (a : Trace C K B m₁ ν Y U)
    (b : AtTime C K B m₁ ν Y U s)
    {V : ℝ → ℝ → ℝ} (h : ∀ t,Continuous (V t)) (l : ∀ t,Periodic (V t))
    (r : TendstoUniformlyOn V (V s) (𝓝 s) (Icc 0 1)) :
    Tendsto (fun t => (pair (V t) (Y t)-pair (V t) (Y s))/(t-s))
      (𝓝[≠] s) (𝓝 (actingAt m₁ ν Y U (V s) s)) := by
  have u := hasDerivAt_iff_tendsto_slope.mp (b.diff _ (h s) (l s))
  apply Metric.tendsto_nhds.mpr
  intro ε i
  let K₀ := allowance C K B
  have g : 0≤K₀ := b.row.nonnegative
  let δ := ε/(K₀+1)
  have d : 0<δ := div_pos i (by positivity)
  have c : ∀ᶠ t in 𝓝[≠] s,t∈Icc (0:ℝ) 1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Icc_mem_nhds b.inside.1 b.inside.2)
  filter_upwards [c,self_mem_nhdsWithin,Metric.tendsto_nhds.mp u δ d,
    (Metric.tendstoUniformlyOn_iff.mp r δ d).filter_mono nhdsWithin_le_nhds] with t j n k o
  have v := a.difference (h t) (l t) (h s) (l s) d.le (fun x m => by
    rw [abs_sub_comm,←Real.dist_eq];exact (o x m).le) (Ioo_subset_Icc_self b.inside) j n
  rw [slope_def_field] at v
  refine (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt v k).trans_eq ?_)
  change K₀*δ+δ=ε
  rw [←add_one_mul]
  exact mul_div_cancel₀ _ (by positivity)
end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.test_c1
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.within_unit
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Trace.smooth_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Trace.increment
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Trace.each
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.countable_tests
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.pair_sub
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Trace.difference
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Trace.simultaneous
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Trace.vary
