import LengthGrowth.LongChords.ZeroLowerClock

/-! # Measurable stresses and spatial derivatives on active times -/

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
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {F U V X Y W Z : ℝ → ℝ → ℝ}
variable {z₁ : Cohort ps c} {Y₁ Y₂ : ℝ → ℝ → ℝ}
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {σ : ℕ → ℝ} {j : ℕ → ℕ}

open Oscillation Oscillation.Rotor Average

variable {J : ℕ → ℝ → ℝ} {f g b₀ : ℝ → ℝ} {B : ℝ} {S : Set ℝ}

def Version (τ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) :=
  ∃ U : ℝ → ℝ → ℝ,Measurable (Function.uncurry U) ∧
    ∀ᵐ s ∂clockVol,0<deriv τ s → F s=ᵐ[sliceVol] U s

def gate (τ f : ℝ → ℝ) (s) := if 0<deriv τ s then f s else 0

namespace Version

theorem clock (c : ContinuousOn f unitSeg) :
    Version τ (fun s _ => f s) := by
  have l : Continuous (fun s => f (trim s)) := c.comp_continuous trim_ct trim_mem
  refine ⟨fun s _ => f (trim s),l.measurable.comp measurable_fst,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s i _
  rw [trim_eq (Ioc_subset_Icc_self i)]

theorem const (τ : ℝ → ℝ) (k : ℝ) : Version τ (fun _ _ => k) :=
  clock continuousOn_const

theorem map₂ (p : Version τ F) (q : Version τ U) {l : ℝ → ℝ → ℝ}
    (i : Measurable (Function.uncurry l)) : Version τ (fun s x => l (F s x) (U s x)) := by
  obtain ⟨A,a,b⟩ := p
  obtain ⟨B,c,d⟩ := q
  refine ⟨fun s x => l (A s x) (B s x),i.comp (a.prodMk c),?_⟩
  filter_upwards [b,d] with s j k t
  filter_upwards [j t,k t] with x g h
  rw [g,h]

theorem map (p : Version τ F) {l : ℝ → ℝ} (i : Measurable l) :
    Version τ (fun s x => l (F s x)) := by
  obtain ⟨A,a,b⟩ := p
  refine ⟨fun s x => l (A s x),i.comp a,?_⟩
  filter_upwards [b] with s j t
  exact (j t).mono fun x g => congrArg l g

theorem integrate (p : Version τ F) :
    AEStronglyMeasurable (gate τ fun s => total (F s)) clockVol := by
  obtain ⟨A,b,c⟩ := p
  have h : StronglyMeasurable (fun s => total (A s)) := by
    simp only [total,intervalIntegral.integral_of_le zero_le_one]
    exact b.stronglyMeasurable.integral_prod_right
  have j : MeasurableSet {s | 0<deriv τ s} := measurableSet_lt measurable_const (measurable_deriv τ)
  apply ((h.indicator j).aestronglyMeasurable (μ:=clockVol)).congr
  filter_upwards [c] with s q
  by_cases t : 0<deriv τ s
  · simp only [indicator_of_mem (show s∈{s | 0<deriv τ s} from t),gate,if_pos t,
      total,intervalIntegral.integral_of_le zero_le_one]
    exact integral_congr_ae (q t).symm
  simp only [indicator_of_notMem (show s∉{s | 0<deriv τ s} from t),gate,if_neg t]

end Version

end

/-! ## Measurable spatial derivatives of active stress fields -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {F U V X Y W Z : ℝ → ℝ → ℝ}
variable {z₁ : Cohort ps c} {Y₁ Y₂ : ℝ → ℝ → ℝ}
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {σ : ℕ → ℝ} {j : ℕ → ℕ}

open Oscillation Oscillation.Rotor Average

variable {J : ℕ → ℝ → ℝ} {f g b₀ : ℝ → ℝ} {B : ℝ} {S : Set ℝ}

theorem Version.slopes (a : Measurable (Function.uncurry F))
    (l : ∀ᵐ s ∂clockVol,0<deriv τ s → EqOn (F s) (U s) unitSeg ∧
      AbsolutelyContinuousOnInterval (U s) 0 1) :
    Version τ U ∧ Version τ (fun s => deriv (U s)) := by
  let t (n : ℕ) := 1/((n:ℝ)+1)
  let d (n : ℕ) (s x : ℝ) := (t n)⁻¹*(F s (x+t n)-F s x)
  have b (n) : Measurable (Function.uncurry (d n)) :=
    measurable_const.mul ((a.comp (measurable_fst.prodMk
      (measurable_snd.add measurable_const))).sub a)
  have v : Tendsto t atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => show t n≠0 from (by unfold t;positivity)⟩
  refine ⟨⟨F,a,?_⟩,⟨fun s x => limsup (fun n => d n s x) atTop,Measurable.limsup b,?_⟩⟩
  · filter_upwards [l] with s p i
    exact slice_open.mono fun x r => ((p i).1 (Ioo_subset_Icc_self r)).symm
  filter_upwards [l] with s p i
  filter_upwards [slice_open,ae_restrict_of_ae (p i).2.ae_differentiableAt] with x r y
  have h := (p i).1.eventuallyEq_of_mem (Icc_mem_nhds r.1 r.2)
  have m := y (by rw [uIcc_of_le zero_le_one];exact Ioo_subset_Icc_self r)
  exact ((h.hasDerivAt_iff.mpr m.hasDerivAt).tendsto_slope_zero.comp v).limsup_eq.symm

theorem Spatial.versions {R₁ : ℕ → ℝ → ℝ → ℝ} (a : Spatial ps R₁ F B)
    (cl : Clocks ps τ μ) (e : ∀ s∈unitSeg,s∈active ps → AbsolutelyContinuousOnInterval (F s) 0 1) :
    Version τ F ∧ Version τ (fun s => deriv (F s)) := by
  let r (x : ℝ) : unitSeg := ⟨trim x,trim_mem x⟩
  have c : Continuous r := trim_ct.subtype_mk _
  have t : Continuous (fun z : Field × unitSeg => z.1 z.2) := continuous_eval
  apply Version.slopes (F:=fun s x => recovered ps F s (r x))
    (t.comp_stronglyMeasurable ((a.strong.comp_measurable measurable_fst).prodMk
      (c.stronglyMeasurable.comp_measurable measurable_snd))).measurable
  filter_upwards [cl.supported,ae_restrict_mem measurableSet_Ioc] with s y i g
  have m := Ioc_subset_Icc_self i
  refine ⟨fun x l => ?_,e s m (y g)⟩
  dsimp only
  rw [a.equals m (y g)]
  exact congrArg (F s) (trim_eq l)

end

/-! ## Space-time measurability of the limiting quadratic cost -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
variable {τ μ : ℝ → ℝ} {F U V X Y W Z : ℝ → ℝ → ℝ}
variable {z₁ : Cohort ps c} {Y₁ Y₂ : ℝ → ℝ → ℝ}
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}
variable {σ : ℕ → ℝ} {j : ℕ → ℕ}

open Oscillation Oscillation.Rotor Average

variable {J : ℕ → ℝ → ℝ} {f g b₀ : ℝ → ℝ} {B : ℝ} {S : Set ℝ}

namespace Version
theorem mul (p : Version τ F) (q : Version τ U) :
    Version τ (fun s x => F s x*U s x) :=
  p.map₂ q (l:=fun a b => a*b) (measurable_fst.mul measurable_snd)

theorem add (p : Version τ F) (q : Version τ U) :
    Version τ (fun s x => F s x+U s x) :=
  p.map₂ q (l:=fun a b => a+b) (measurable_fst.add measurable_snd)

theorem sub (p : Version τ F) (q : Version τ U) :
    Version τ (fun s x => F s x-U s x) :=
  p.map₂ q (l:=fun a b => a-b) (measurable_fst.sub measurable_snd)

theorem div (p : Version τ F) (q : Version τ U) :
    Version τ (fun s x => F s x/U s x) :=
  p.map₂ q (l:=fun a b => a/b) (measurable_fst.div measurable_snd)

theorem sq (p : Version τ F) : Version τ (fun s x => F s x^2) :=
  p.map (l:=fun a => a^2) (measurable_id.pow_const _)

theorem sqrt (p : Version τ F) : Version τ (fun s x => √(F s x)) :=
  p.map Real.continuous_sqrt.measurable

end Version

namespace Limit
variable (e₀ : Limit z₁ τ μ Y₁ Y₂)
include e₀

theorem active_ac (i : s∈unitSeg) (t : s∈active ps) :
    AbsolutelyContinuousOnInterval (fieldX μ Y₁ Y₂ s) 0 1 ∧
    AbsolutelyContinuousOnInterval (fieldY μ Y₁ Y₂ s) 0 1 := by
  obtain ⟨_,_,_,v⟩ := e₀.active_visit i t
  exact v.ac

theorem versions :
    (Version τ (fieldX μ Y₁ Y₂) ∧ Version τ (fun s => deriv (fieldX μ Y₁ Y₂ s))) ∧
    (Version τ (fieldY μ Y₁ Y₂) ∧ Version τ (fun s => deriv (fieldY μ Y₁ Y₂ s))) :=
  ⟨Spatial.versions e₀.fields.1 e₀.clocks (fun _ i t => (e₀.active_ac i t).1),
    Spatial.versions e₀.fields.2 e₀.clocks (fun _ i t => (e₀.active_ac i t).2)⟩

theorem mu_ct : ContinuousOn μ unitSeg := by
  simpa only [uIcc_of_le zero_le_one] using e₀.clocks.ac.continuousOn

theorem rad_version :
    Version τ (fun s => rad (fieldX μ Y₁ Y₂ s) (fieldY μ Y₁ Y₂ s)) :=
  (e₀.versions.1.1.sq.add e₀.versions.2.1.sq).sqrt

theorem square_version : Version τ (square μ Y₁ Y₂) := by
  obtain ⟨⟨p,a⟩,⟨q,b⟩⟩ := e₀.versions
  have r := e₀.rad_version.sqrt.sq
  have d := (Version.clock e₀.mu_ct).div ((Version.const τ mean).mul r)
  have i := (a.mul (p.div r)).add (b.mul (q.div r))
  have j := (b.mul (p.div r)).sub (a.mul (q.div r))
  exact ((Version.const τ 1).div d).mul
    (((Version.const τ (3/2)).mul i.sq).add ((Version.const τ 3).mul j.sq))
end Limit

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Version.integrate
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Version.slopes
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Spatial.versions
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Limit.square_version
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Limit.versions
