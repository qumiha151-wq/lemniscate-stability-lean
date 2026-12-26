import LengthGrowth.LongChords.DevelopmentLoss
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Existence and equivalent formulations of the development test -/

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
variable {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Test
variable (c : ClosedFrenetCurve)


open scoped NNReal
def field (r s x : ℝ) := c.curvature s - sin x/r

theorem lip (p : 0<r) (s : ℝ) :
    LipschitzWith (⟨1/r,by positivity⟩ : ℝ≥0) (field c r s) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq,field,sub_sub_sub_cancel_left,←sub_div,abs_div,abs_of_pos p]
  change _ ≤ 1/r*|x-y|
  rw [one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (abs_sin_sub_sin_le y x |>.trans_eq (abs_sub_comm y x)) p.le

theorem local_solution (p : 0<r) (a x : ℝ) (T : ℝ≥0) :
    ∃ δ : ℝ → ℝ, δ a = x ∧
      ∀ s ∈ Ioo (a-(T:ℝ)) (a+T), HasDerivAt δ (field c r s (δ s)) s := by
  let J := Icc (a-(T:ℝ)) (a+T)
  let t : J := ⟨a,sub_le_self _ T.coe_nonneg,le_add_of_nonneg_right T.coe_nonneg⟩
  obtain ⟨M,h⟩ := (isCompact_Icc (a:=a-(T:ℝ)) (b:=a+T)).exists_bound_of_continuousOn
    c.curvature_continuous.continuousOn
  let L : ℝ≥0 := ⟨|M|+1/r,by positivity⟩
  have z : IsPicardLindelof (field c r) t x (L*T) 0 L ⟨1/r,by positivity⟩ := by
    refine ⟨fun s _ => (lip c p s).lipschitzOnWith,
      fun y _ => (c.curvature_continuous.sub continuous_const).continuousOn,?_,?_⟩
    · intro s hs y _
      refine (norm_sub_le _ _).trans (add_le_add ((h s hs).trans (le_abs_self _)) ?_)
      rw [Real.norm_eq_abs,abs_div,abs_of_pos p]
      exact div_le_div_of_nonneg_right (abs_sin_le_one _) p.le
    · simp [t,add_sub_cancel_left,sub_sub_cancel]
  obtain ⟨δ,h0,hδ⟩ := z.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨δ,h0,fun s hs =>
    (hδ s ⟨hs.1.le,hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)⟩
end Test

end

/-! ## Patching centered intervals at any seam -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Test
variable (c : ClosedFrenetCurve)


open scoped NNReal
theorem agree (p : 0<r) {f g : ℝ → ℝ} (hu : 0<u) (hv : 0<v)
    (hf : ∀ s ∈ Ioo (a-u) (a+u), HasDerivAt f (field c r s (f s)) s)
    (hg : ∀ s ∈ Ioo (a-v) (a+v), HasDerivAt g (field c r s (g s)) s)
    (h : f a=g a) (sf : |s-a|<u) (sg : |s-a|<v) : f s=g s := by
  have m := lt_min hu hv
  apply ODE_solution_unique_of_mem_Ioo (v:=field c r) (s:=fun _ => univ)
    (a:=a-min u v) (b:=a+min u v)
    (fun t _ => (lip c p t).lipschitzOnWith)
    ⟨sub_lt_self _ m,lt_add_of_pos_right _ m⟩
    (fun x hx => ⟨hf x (by
      have := min_le_left u v
      constructor <;> linarith only [this,hx.1,hx.2]),mem_univ _⟩)
    (fun x hx => ⟨hg x (by
      have := min_le_right u v
      constructor <;> linarith only [this,hx.1,hx.2]),mem_univ _⟩) h
  constructor <;> linarith only [(abs_lt.mp (lt_min sf sg)).1,(abs_lt.mp (lt_min sf sg)).2]

theorem solve (p : 0<r) (a x : ℝ) : ∃! δ : ℝ → ℝ, δ a=x ∧ Develop c r δ := by
  choose f h0 d using local_solution c p a x
  let R (s : ℝ) : ℝ≥0 := ⟨|s-a|+1,by positivity⟩
  let δ (s : ℝ) := f (R s) s
  have hd : Develop c r δ := by
    intro s
    have sr : |s-a|<(R s:ℝ) := lt_add_one _
    have hit : δ =ᶠ[𝓝 s] f (R s) := by
      have e : ∀ᶠ t in 𝓝 s, |t-a|<(R s:ℝ) :=
        (((continuous_id'.sub continuous_const).abs).tendsto s).eventually (eventually_lt_nhds sr)
      filter_upwards [e] with t ht
      exact agree c p (f:=f (R t)) (s:=t) (g:=f (R s)) (a:=a) (by change 0 < |t-a|+1;positivity)
        ((abs_nonneg _).trans_lt sr) (d (R t)) (d (R s)) ((h0 _).trans (h0 _).symm)
        (lt_add_one _) ht
    have at_s := d (R s) s (by
      constructor <;> linarith only [(abs_lt.mp sr).1,(abs_lt.mp sr).2])
    change HasDerivAt δ (field c r s (δ s)) s
    rw [hit.eq_of_nhds]
    exact at_s.congr_of_eventuallyEq hit
  refine ⟨δ,⟨h0 (R a),hd⟩,?_⟩
  rintro g ⟨g0,dg⟩
  exact ODE_solution_unique_univ (v:=field c r) (s:=fun _ => univ)
    (fun s => (lip c p s).lipschitzOnWith) (fun s => ⟨dg s,mem_univ _⟩)
    (fun s => ⟨hd s,mem_univ _⟩) (g0.trans (h0 (R a)).symm)
end Test

end

/-! ## Existence, arbitrary choices and minimization over seams -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}

namespace Trajectory
open Test FreeElasticScalar
variable (f : ForwardImmersion)
theorem development_criterion (hf : f.IsNormalFEF) :
    f.HasQuarterLengthBound ↔ DevelopmentBound f := by
  refine ⟨fun h => ?_,from_development f hf⟩
  obtain ⟨B,b⟩ := all_angles f h
  refine ⟨B,fun t ht => ?_⟩
  obtain ⟨δ,⟨_,d⟩,_⟩ := solve (slice f (zero_le_one.trans ht))
    (fourthRoot_pos (zero_lt_one.trans_le ht)) 0 0
  exact ⟨0,δ,d,b t ht 0 δ d⟩

theorem uniform_criterion (hf : f.IsNormalFEF) :
    f.HasQuarterLengthBound ↔ UniformLoss f := by
  refine ⟨all_angles f,fun h => (development_criterion f hf).mpr ?_⟩
  obtain ⟨B,b⟩ := h
  refine ⟨B,fun t ht => ?_⟩
  obtain ⟨δ,⟨_,d⟩,_⟩ := solve (slice f (zero_le_one.trans ht))
    (fourthRoot_pos (zero_lt_one.trans_le ht)) 0 0
  exact ⟨0,δ,d,b t ht 0 δ d⟩

def values (c : ClosedFrenetCurve) (r : ℝ) : Set ℝ :=
  {y | ∃ a δ, Develop c r δ ∧ loss c r a δ=y}

theorem infimum_criterion (hf : f.IsNormalFEF) :
    f.HasQuarterLengthBound ↔
      ∃ B : ℝ, ∀ t (h : 1≤t), sInf (values (slice f (zero_le_one.trans h)) (fourthRoot t))≤B := by
  rw [development_criterion f hf]
  constructor
  · rintro ⟨B,b⟩
    refine ⟨B,fun t h => ?_⟩
    obtain ⟨a,δ,d,z⟩ := b t h
    apply le_trans _ z
    refine csInf_le ⟨0,?_⟩ ⟨a,δ,d,rfl⟩
    rintro _ ⟨a',δ',d',rfl⟩
    exact (d'.bounds (fourthRoot_pos (zero_lt_one.trans_le h)) a').1
  rintro ⟨B,b⟩
  refine ⟨B+1,fun t h => ?_⟩
  obtain ⟨δ,⟨_,d⟩,_⟩ := solve (slice f (zero_le_one.trans h))
    (fourthRoot_pos (zero_lt_one.trans_le h)) 0 0
  obtain ⟨y,⟨a,g,hg,rfl⟩,z⟩ := exists_lt_of_csInf_lt
    (show (values (slice f (zero_le_one.trans h)) (fourthRoot t)).Nonempty from
      ⟨_,0,δ,d,rfl⟩) ((b t h).trans_lt (lt_add_one _))
  exact ⟨a,g,hg,z.le⟩
end Trajectory

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Test.local_solution
#print axioms LengthGrowth.LongChords.Test.solve
#print axioms LengthGrowth.LongChords.Trajectory.development_criterion
#print axioms LengthGrowth.LongChords.Trajectory.uniform_criterion
#print axioms LengthGrowth.LongChords.Trajectory.infimum_criterion
