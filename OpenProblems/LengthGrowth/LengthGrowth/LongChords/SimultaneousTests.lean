import LengthGrowth.LongChords.LossDistribution

/-! # A common full-measure set for the dual lower bound -/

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

namespace Dissipation
open Label Label.Geometry Average
variable {B : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ}

open Frenet
variable {R₀ W₁ W₂ : ℝ → ℝ} {ν : ℝ → Field → ℝ}

structure Data (m : ℝ) (R₀ W₁ W₂ : ℝ → ℝ) : Prop where
  mass : 0<m
  one : Continuous W₁
  two : Continuous W₂
  root : Continuous R₀
  pos : ∀ x,0<R₀ x

theorem active_pick (i : s∈Icc 0 1) (h : s∈active ps) :
    ∃ j : ℕ → ℕ,Tendsto j atTop atTop ∧
      ∃ D : ℝ,∀ n,(ps (j n)).loss ((ps (j n)).phys s)≤D := by
  have e : 0<Weighted.topSpeed (weights ps) s := h
  have f : ∃ᶠ n in atTop,Weighted.topSpeed (weights ps) s/2<weights ps n s :=
    frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_eventually_le atTop
      (Eventually.of_forall fun n => ((ps n).speed_bounds (trim s)).1)) (half_lt_self e)
  choose j b d using fun n => ((eventually_ge_atTop n).and_frequently f).exists
  exact ⟨j,tendsto_atTop_mono b tendsto_id,_,fun n =>
    (ps (j n)).loss_bound (half_pos e) (by
      have y := (d n).le
      rwa [weights,trim_eq i] at y)⟩
theorem regular (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (i : s∈Icc 0 1) (h : s∈active ps) :
    Data (m₁ s) (limitRoot m₁ Y₁ Y₂ s) (limit1 m₁ Y₁ Y₂ s) (limit2 m₁ Y₁ Y₂ s) := by
  obtain ⟨j,v,D,p⟩ := active_pick i h
  have a := (v₁.subsequence v).paired (r₁:=fun _ => s) (D:=D) i
    (fun _ => i) tendsto_const_nhds p
  have k : 0<bound c M := zero_lt_one.trans_le (frameAt u₁ first 0 s i).large
  exact ⟨(one_div_pos.mpr k).trans_le (v₁.positive_mass i),a.one.lim,a.two.lim,
    a.sample.root.lim,a.sample.positive⟩

theorem Positive.ct {L₁ : Field → ℝ} (h : Positive B L₁) : Continuous L₁ := by
  have k := LipschitzWith.of_dist_le_mul (K:=B.toNNReal) (f:=L₁) (fun q r =>
    (h.lip q r).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg))
  exact k.continuous

abbrev Row := Field × Field
abbrev Encoded := Field × Row × Row × Row
def record (f : ℝ → ℝ) : Row := (field f,field (deriv f))
def encode (q f g : ℝ → ℝ) : Encoded :=
  (field q,record (fun x => q x*f x),record (fun x => q x*g x),field f,field g)
def linear (W : ℝ → ℝ) (e : Row) :=
  extendField e.1 1*W 1-extendField e.1 0*W 0 - pair (extendField e.2) W

theorem linear_eq (W : ℝ → ℝ) (h : ContDiff ℝ 1 f) :
    linear W (record f)=Frenet.functional W f := by
  simp only [linear,record,Frenet.functional,extend_field h.continuous.continuousOn
    (right_mem_Icc.mpr zero_le_one),extend_field h.continuous.continuousOn (left_mem_Icc.mpr zero_le_one)]
  congr 1
  apply intervalIntegral.integral_congr
  intro x i
  rw [uIcc_of_le zero_le_one] at i
  simp only [extend_field (h.continuous_deriv le_rfl).continuousOn i]
end Dissipation
end Material
end Recovery

end

/-! ## Continuity of the dual pairing on test data -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Dissipation
open Label Label.Geometry Average
variable {B : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ}

open Frenet
variable {R₀ W₁ W₂ : ℝ → ℝ} {ν : ℝ → Field → ℝ}

theorem extend_cont {Z : Type*} [TopologicalSpace Z] {Q : Z → Field} {v : Z → ℝ}
    (a : Continuous Q) (b : Continuous v) :
    Continuous (fun z => extendField (Q z) (v z)) :=
  a.eval ((trim_ct.comp b).subtype_mk (fun _ => trim_mem _))

theorem linear_ct (h : Continuous W₁) : Continuous (linear W₁) := by
  have x (t : ℝ) : Continuous (fun e : Row => extendField e.1 t*W₁ t) :=
    (extend_cont continuous_fst continuous_const).mul continuous_const
  have y : Continuous (fun e : Row => pair (extendField e.2) W₁) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=fun (e : Row) t => extendField e.2 t*W₁ t)
      ((extend_cont (continuous_snd.comp continuous_fst) continuous_snd).mul
        (h.comp continuous_snd)) _ _
  exact ((x 1).sub (x 0)).sub y

def quadratic (m : ℝ) (R₀ W₁ W₂ : ℝ → ℝ) (e : Encoded) (x) :=
  extendField e.1 x*normalForm m R₀ W₁ W₂
    (extendField e.2.2.2.1) (extendField e.2.2.2.2) x

theorem quad_ct (h : Data m R₀ W₁ W₂) :
    Continuous (Function.uncurry (quadratic m R₀ W₁ W₂)) := by
  have p := h.root.comp (@continuous_snd Encoded ℝ _ _)
  have k (e : Encoded × ℝ) : R₀ e.2^2≠0 := pow_ne_zero _ (h.pos _).ne'
  have r := (h.one.comp continuous_snd).div (p.pow 2) k
  have t := (h.two.comp continuous_snd).div (p.pow 2) k
  have d : Continuous (fun e : Encoded × ℝ => density m R₀ e.2/3) :=
    (continuous_const.div (continuous_const.mul (p.pow 2))
      (fun e => mul_ne_zero Oscillation.Rotor.cycle.mean_pos.ne' (k e))).div_const _
  have a : Continuous (fun e : Encoded × ℝ => extendField e.1.2.2.2.1 e.2) :=
    extend_cont (by fun_prop) continuous_snd
  have b : Continuous (fun e : Encoded × ℝ => extendField e.1.2.2.2.2 e.2) :=
    extend_cont (by fun_prop) continuous_snd
  have j : Continuous (fun e : Encoded × ℝ => extendField e.1.1 e.2) :=
    extend_cont (by fun_prop) continuous_snd
  exact j.mul (d.mul ((continuous_const.mul (((a.mul r).add (b.mul t)).pow 2)).add
    (((b.mul r).sub (a.mul t)).pow 2)))

def value (m : ℝ) (R₀ W₁ W₂ : ℝ → ℝ) (e : Encoded) :=
  2*(linear W₁ e.2.1+linear W₂ e.2.2.1) - total (quadratic m R₀ W₁ W₂ e)

theorem value_ct (h : Data m R₀ W₁ W₂) : Continuous (value m R₀ W₁ W₂) :=
  (continuous_const.mul (((linear_ct h.one).comp (continuous_fst.comp continuous_snd)).add
    ((linear_ct h.two).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))))).sub
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (quad_ct h) _ _)

theorem value_eq (a : ContDiff ℝ 1 f) (b : ContDiff ℝ 1 g) (j : ContDiff ℝ 1 q) :
    value m R₀ W₁ W₂ (encode q f g)=dualValue m R₀ W₁ W₂ f g q := by
  simp only [value,encode,dualValue,linear_eq W₁ (j.mul a),linear_eq W₂ (j.mul b)]
  congr 1
  apply intervalIntegral.integral_congr
  intro x i
  rw [uIcc_of_le zero_le_one] at i
  simp only [quadratic,normalForm,costForm,parallelPart,transversePart,
    extend_field a.continuous.continuousOn i,extend_field b.continuous.continuousOn i,
    extend_field j.continuous.continuousOn i]
end Dissipation
end Material
end Recovery

end

/-! ## A single full-measure set for all smooth nonnegative weights and vectors -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Dissipation
open Label Label.Geometry Average
variable {B : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ}

open Frenet
variable {R₀ W₁ W₂ : ℝ → ℝ} {ν : ℝ → Field → ℝ}

structure Test where
  a : ℝ → ℝ
  b : ℝ → ℝ
  q : ℝ → ℝ
  ca : ContDiff ℝ 1 a
  cb : ContDiff ℝ 1 b
  cq : ContDiff ℝ 1 q
  pos : ∀ x∈Icc 0 1,0≤q x

def Test.code (v : Test) := encode v.q v.a v.b

def Lower (m α : ℝ) (R₀ W₁ W₂ : ℝ → ℝ) (L : Field → ℝ) : Prop :=
  ∀ f g q,ContDiff ℝ 1 f → ContDiff ℝ 1 g → ContDiff ℝ 1 q →
    (∀ x∈Icc 0 1,0≤q x) → α*dualValue m R₀ W₁ W₂ f g q≤L (field q)

theorem Distribution.simultaneous (h : Distribution u₁ τ m₁ ν) (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) :
    ∀ᵐ t ∂clockVol,Lower (m₁ t) (deriv τ t) (limitRoot m₁ Y₁ Y₂ t)
      (limit1 m₁ Y₁ Y₂ t) (limit2 m₁ Y₁ Y₂ t) (ν t) := by
  let Z := Set.range Test.code
  let z : Test := ⟨fun _ => 0,fun _ => 0,fun _ => 0,contDiff_const,contDiff_const,contDiff_const,
    fun _ _ => le_rfl⟩
  let _ : Nonempty Z := ⟨⟨_,z,rfl⟩⟩
  let d := TopologicalSpace.denseSeq Z
  have p (e : Z) : ∀ᵐ t ∂clockVol,deriv τ t*
      value (m₁ t) (limitRoot m₁ Y₁ Y₂ t) (limit1 m₁ Y₁ Y₂ t) (limit2 m₁ Y₁ Y₂ t) e≤ν t e.val.1 := by
    obtain ⟨e,⟨w,rfl⟩⟩ := e
    simp only [Test.code,value_eq w.ca w.cb w.cq]
    exact v₁.dual_lower w.ca w.cb w.cq w.pos (h.localize _ w.cq.continuous)
  filter_upwards [ae_all_iff.mpr (fun n => p (d n)),v₁.clock.supported,v₁.clock.speed_range,
    ae_restrict_mem measurableSet_Ioc] with t k l r i
  intro f g q a b j y
  rcases r.1.eq_or_lt with u|u
  · rw [←u,zero_mul]
    apply (h.positive t).pos
    intro x
    change 0≤field q x
    rw [field_eq j.continuous.continuousOn]
    exact y _ x.property
  have m := regular v₁ (Ioc_subset_Icc_self i) (l u)
  have all (e : Z) : deriv τ t*value (m₁ t) (limitRoot m₁ Y₁ Y₂ t)
      (limit1 m₁ Y₁ Y₂ t) (limit2 m₁ Y₁ Y₂ t) e≤ν t e.val.1 := by
    exact (TopologicalSpace.denseRange_denseSeq Z).induction_on
      (p:=fun e => deriv τ t*value (m₁ t) (limitRoot m₁ Y₁ Y₂ t)
        (limit1 m₁ Y₁ Y₂ t) (limit2 m₁ Y₁ Y₂ t) e≤ν t e.val.1) e
      (isClosed_le (continuous_const.mul ((value_ct m).comp continuous_subtype_val))
        ((h.positive t).ct.comp (continuous_fst.comp continuous_subtype_val))) k
  let w : Test := ⟨f,g,q,a,b,j,y⟩
  have o := all ⟨encode q f g,w,rfl⟩
  rw [value_eq a b j] at o
  exact o
end Dissipation
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.active_pick
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.regular
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Positive.ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.linear_eq
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.extend_cont
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.linear_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.quad_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.value_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.value_eq
#print axioms LengthGrowth.LongChords.Recovery.Material.Dissipation.Distribution.simultaneous
