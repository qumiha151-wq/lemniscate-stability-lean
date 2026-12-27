import LengthGrowth.LongChords.ChordScales

/-! # Uniform differentiation of integrals over moving intervals -/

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

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ}

theorem uniform_of_joint {ι : Type*} {p : Filter ι} {f : ι → ℝ → ℝ} (a : Continuous g)
    (b : ∀ x,Tendsto (fun z : ι × ℝ => f z.1 z.2) (p ×ˢ 𝓝 x) (𝓝 (g x))) :
    TendstoUniformlyOn f g p (Icc 0 1) := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
  apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro x _
  apply Tendsto.mono_left _ (Filter.prod_mono le_rfl nhdsWithin_le_nhds)
  exact (((a.tendsto x).comp tendsto_snd).prodMk_nhds (b x)).mono_right (nhds_le_uniformity _)

theorem primitive_error {ι : Type*} {p : Filter ι} [p.IsCountablyGenerated]
    {f : ι → ℝ → ℝ} (a : ∀ i,Continuous (f i)) (b : LocInt g)
    (e : ∀ i x,|f i x|≤K) (r : ∀ᵐ x,Tendsto (fun i => f i x) p (𝓝 (g x))) (s t : ℝ) :
    Tendsto (fun i => ∫ x in s..t,|f i x-g x|) p (𝓝 0) := by
  have y := b s t
  have m : AEStronglyMeasurable g (volume.restrict (uIoc s t)) := by
    rcases le_total s t with i|i
    · rw [uIoc_of_le i]; exact y.aestronglyMeasurable
    rw [uIoc_of_ge i]; exact y.symm.aestronglyMeasurable
  rw [show (0:ℝ)=(∫ _ in s..t,(0:ℝ)) by simp]
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun x => K+|g x|)
    (Eventually.of_forall fun i => continuous_abs.comp_aestronglyMeasurable ((a i).aestronglyMeasurable.sub m)) _
      (intervalIntegrable_const.add y.abs)
  · filter_upwards [r] with x l
    intro _
    simpa using (l.sub (tendsto_const_nhds (x:=g x))).abs
  exact Eventually.of_forall fun i => Eventually.of_forall fun x _ => by
    rw [Real.norm_eq_abs,abs_abs]
    exact (abs_sub _ _).trans (add_le_add (e _ _) le_rfl)

theorem back_limit {ι : Type*} {p : Filter ι} [p.IsCountablyGenerated]
    {f : ι → ℝ → ℝ} (a : ∀ i,Continuous (f i)) (b : LocInt g)
    (e : ∀ i x,|f i x|≤K) (r : ∀ᵐ x,Tendsto (fun i => f i x) p (𝓝 (g x))) (j : 0<h) :
    TendstoUniformlyOn (fun i => back h (f i)) (back h g) p (Icc 0 1) := by
  have v := primitive_error a b e r (-h) 1
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε d
  filter_upwards [v.eventually (gt_mem_nhds d)] with i u
  intro x k
  rw [dist_comm,Real.dist_eq,back,back,
    ←intervalIntegral.integral_sub ((a i).intervalIntegrable _ _) (b _ _)]
  have m := sub_le_self x j.le
  apply (intervalIntegral.abs_integral_le_integral_abs m).trans_lt
  apply lt_of_le_of_lt _ u
  exact intervalIntegral.integral_mono_interval (by linarith only [k.1]) m k.2
    (Eventually.of_forall fun _ => abs_nonneg _) (((a i).intervalIntegrable _ _).sub (b _ _)).abs

end Balance
end Material
end Recovery

end

/-! ## Moving endpoints and uniform differentiation of short integrals -/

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

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ}

theorem shrink_average {ι : Type*} {p : Filter ι} {l a b : ι → ℝ}
    (c : Continuous (Function.uncurry F)) (u : Tendsto l p (𝓝 s))
    (i : Tendsto a p (𝓝 x)) (j : Tendsto b p (𝓝 x)) (e : ∀ᶠ r in p,b r≠a r) :
    Tendsto (fun r => (∫ y in a r..b r,F (l r) y)/(b r-a r)) p (𝓝 (F s x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε d
  obtain ⟨δ,z,w⟩ := Metric.continuousAt_iff.mp (c.continuousAt (x:=(s,x))) _ (half_pos d)
  filter_upwards [e,Metric.tendsto_nhds.mp u _ z,Metric.tendsto_nhds.mp i _ z,
    Metric.tendsto_nhds.mp j _ z] with r q t v g
  have f : Continuous (F (l r)) := c.comp (continuous_const.prodMk continuous_id)
  have n : b r-a r≠0 := sub_ne_zero.mpr q
  have k : (∫ y in a r..b r,F (l r) y)/(b r-a r)-F s x=
      (∫ y in a r..b r,F (l r) y-F s x)/(b r-a r) := by
    rw [intervalIntegral.integral_sub (f.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const,smul_eq_mul,sub_div,mul_div_cancel_left₀ _ n]
  rw [Real.dist_eq,k,abs_div]
  apply lt_of_le_of_lt _ (half_lt_self d)
  rw [div_le_iff₀ (abs_pos.mpr n),←Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y m
  have ge : dist y x<δ := by
    rw [Real.dist_eq,abs_lt] at v g ⊢
    rcases mem_uIoc.mp m with r|r <;> constructor <;> linarith
  rw [Real.norm_eq_abs,←Real.dist_eq]
  exact (w (x:=(l r,y)) (by rw [Prod.dist_eq];exact max_lt t ge)).le

theorem boundary_term (c : Continuous (Function.uncurry F)) (h) :
    TendstoUniformlyOn (fun t w => (∫ x in w-t..w-h,F t x)/(t-h))
      (fun w => F h (w-h)) (𝓝[≠] h) (Icc 0 1) := by
  apply uniform_of_joint (c.comp (continuous_const.prodMk (continuous_id.sub continuous_const)))
  intro x
  let p := (𝓝[≠] h) ×ˢ 𝓝 x
  have i : Tendsto Prod.fst p (𝓝 h) := tendsto_fst.mono_right nhdsWithin_le_nhds
  have j : Tendsto Prod.snd p (𝓝 x) := tendsto_snd
  have e : ∀ᶠ r in p,r.2-h≠r.2-r.1 := by
    filter_upwards [(show Tendsto Prod.fst p (𝓝[≠] h) from tendsto_fst).eventually
      self_mem_nhdsWithin] with r n
    exact fun l => (show r.1≠h from n) (by linarith only [l])
  apply (shrink_average c i (j.sub i) (j.sub_const h) e).congr'
  exact Eventually.of_forall fun r => by simp only [sub_sub_sub_cancel_left]

theorem end_term (c : Continuous (Function.uncurry F)) (h) :
    TendstoUniformlyOn (fun t w => (∫ x in h..t,F w x)/(t-h))
      (fun w => F w h) (𝓝[≠] h) (Icc 0 1) := by
  apply uniform_of_joint (c.comp (continuous_id.prodMk continuous_const))
  intro x
  let p := (𝓝[≠] h) ×ˢ 𝓝 x
  have i : Tendsto Prod.fst p (𝓝[≠] h) := tendsto_fst
  have j : Tendsto Prod.snd p (𝓝 x) := tendsto_snd
  exact shrink_average c j tendsto_const_nhds (i.mono_right nhdsWithin_le_nhds)
    (i.eventually self_mem_nhdsWithin)

end Balance
end Material
end Recovery

end

/-! ## Uniform differentiation of the signed remainder -/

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

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ}

theorem endpoints_joint (u : Continuous X) (v : Continuous V) (κ) :
    Continuous (Function.uncurry (endpoints κ X V)) :=
  ((bare_ct u v κ).comp (continuous_snd.prodMk continuous_fst)).add
    ((bare_ct u v κ).comp (continuous_snd.prodMk (continuous_fst.sub continuous_snd)))

def bareSlope (κ : ℝ) (X V : ℝ → ℝ) (h t x) := slope (fun r => bare κ X V r x) h t
def remSpeed (κ : ℝ) (X V : ℝ → ℝ) (h w) :=
  back h (speedBare κ X V h) w-bare κ X V h w

theorem bareSlope_ct (u : Continuous X) (v : Continuous V) (κ h t) :
    Continuous (bareSlope κ X V h t) := by
  simp only [show bareSlope κ X V h t=
      (fun x => (bare κ X V t x-bare κ X V h x)/(t-h)) by funext x;exact slope_def_field _ _ _]
  exact ((bare_fix u v κ t).sub (bare_fix u v κ h)).div_const _

theorem remSpeed_ct (d : Slice C X V) (k : 0<κ) (p : 0<h) :
    Continuous (remSpeed κ X V h) :=
  (back_ct (bare_speed_int d k p) h).sub (bare_fix d.one.continuous d.two.continuous κ h)

theorem remainder_step (d : Slice C X V) (κ h t w) :
    slope (fun r => remainder κ X V r w) h t=
     back h (bareSlope κ X V h t) w+
       (∫ x in w-t..w-h,bare κ X V t x)/(t-h)-(∫ x in h..t,endpoints κ X V w x)/(t-h) := by
  have i := bare_fix d.one.continuous d.two.continuous κ
  have j := ends_ct d.one.continuous d.two.continuous κ w
  have e : back h (bareSlope κ X V h t) w=
      ((∫ x in w-h..w,bare κ X V t x)-(∫ x in w-h..w,bare κ X V h x))/(t-h) := by
    simp only [back,bareSlope,slope_def_field]
    rw [intervalIntegral.integral_div,intervalIntegral.integral_sub ((i t).intervalIntegrable _ _)
      ((i h).intervalIntegrable _ _)]
  rw [e,slope_def_field]
  have a := intervalIntegral.integral_add_adjacent_intervals
    ((i t).intervalIntegrable (μ:=volume) (w-t) (w-h)) ((i t).intervalIntegrable (w-h) w)
  simp only [remainder,back,by_prim j h t,←a]
  ring

theorem remainder_limit (d : Slice C X V) (k : 0<κ) (p : 0<h) :
    TendstoUniformlyOn (fun t w => slope (fun r => remainder κ X V r w) h t)
      (remSpeed κ X V h) (𝓝[≠] h) (Icc 0 1) := by
  have u := d.one.continuous
  have v := d.two.continuous
  have z := back_limit (bareSlope_ct u v κ h) (bare_speed_int d k p) (bare_slope_cap d k p)
    ((bare_deriv d k p).mono fun _ b => hasDerivAt_iff_tendsto_slope.mp b) p
  have f := boundary_term (bare_ct u v κ) h
  have g := end_term (endpoints_joint u v κ) h
  apply (((z.add f).sub g).congr (Eventually.of_forall fun t w _ => (remainder_step d κ h t w).symm)).congr_right
  intro w _
  simp only [Pi.add_apply,Pi.sub_apply,endpoints,remSpeed]
  ring

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.uniform_of_joint
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.primitive_error
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.back_limit
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.shrink_average
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.boundary_term
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.end_term
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.endpoints_joint
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.bareSlope_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.remSpeed_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.remainder_step
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.remainder_limit
