import LengthGrowth.LongChords.ZeroLocus

/-! # The spatial BV representative and uniqueness of stress -/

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
variable {f g q l : ℝ → ℝ} {u₀ : ℕ → ℝ → ℝ}

open Function (rightLim)
theorem translate_right (x : ℝ) :
    Tendsto (fun y => x+y) (𝓝[>] (0:ℝ)) (𝓝[>] x) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,(eventually_mem_nhdsWithin).mono fun y j => ?_⟩
  · simpa using ((tendsto_id.mono_left
      (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))).const_add x)
  · exact lt_add_of_pos_right x (show 0<y from j)

namespace BV
variable (e : BV A b f)
include e
theorem right (x) : Tendsto f (𝓝[>] x) (𝓝 (rightLim f x)) := by
  obtain ⟨g,r⟩ := e.control
  apply tendsto_rightLim_of_tendsto
  refine ⟨rightLim (fun y => f y+g y) x-rightLim g x,?_⟩
  simpa using (r.plus.tendsto_rightLim x).sub (r.mono.tendsto_rightLim x)

theorem translate (x) : Tendsto (fun y => f (x+y)) (𝓝[>] (0:ℝ)) (𝓝 (rightLim f x)) :=
  (e.right x).comp (translate_right x)

theorem version : BV A b (rightLim f) := by
  obtain ⟨g,r⟩ := e.control
  have v (x) := (r.mono.tendsto_rightLim x).comp (translate_right x)
  refine ⟨fun x => ?_,fun x => le_of_tendsto (e.right x).abs
    (Eventually.of_forall e.bound),fun x => rightLim g x-rightLim g 0,?_,by simp,?_⟩
  · exact tendsto_nhds_unique (e.translate _) ((e.translate x).congr'
      (Eventually.of_forall fun y => by dsimp only;rw [add_right_comm x 1 y,e.periodic]))
  · intro x y h
    rw [sub_sub_sub_cancel_right]
    exact le_of_tendsto_of_tendsto' ((e.translate y).sub (e.translate x)).abs
      ((v y).sub (v x)) (fun z => r.diff (add_le_add h (le_refl z)))
  · intro x
    rw [sub_sub_sub_cancel_right]
    exact le_of_tendsto ((v (x+1)).sub (v x)) (Eventually.of_forall fun y => by
      simp only [Function.comp_apply,add_right_comm x 1 y];exact r.shift _)

theorem version_ae : rightLim f =ᵐ[volume] f := by
  filter_upwards [e.localBV.ae_differentiableAt] with x a
  exact a.continuousAt.continuousWithinAt.rightLim_eq
end BV

end

/-! ## Recovering a global representative from one spatial period -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
variable {f g q l : ℝ → ℝ} {u₀ : ℕ → ℝ → ℝ}

open Function (rightLim)

theorem right_eq (i : BV A b f) (j : BV A b g)
    (a : f =ᵐ[sliceVol] g) : rightLim f=rightLim g := by
  have d (y : ℝ) (l : y∈Ico (0:ℝ) 1) : rightLim f y=rightLim g y := by
    by_contra h
    have e : ∀ᶠ x in 𝓝[>] y, f x≠g x := (((i.right y).sub (j.right y)).eventually_ne (sub_ne_zero.mpr h)).mono
      fun _ k => sub_ne_zero.mp k
    obtain ⟨z,u,r⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp e
    rw [EventuallyEq,sliceVol,ae_restrict_iff' measurableSet_Ioc,ae_iff] at a
    have z₁ : volume (Ioo y (min z 1))=0 := by
      apply measure_mono_null _ a
      intro x k
      exact fun v => r (show x∈Ioo y z from ⟨k.1,k.2.trans_le (min_le_left _ _)⟩)
        (v ⟨l.1.trans_lt k.1,k.2.le.trans (min_le_right _ _)⟩)
    rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero,sub_nonpos] at z₁
    exact (lt_min (show y<z from u) l.2).not_ge z₁
  funext x
  obtain ⟨n,z,_⟩ := existsUnique_sub_zsmul_mem_Ico zero_lt_one x 0
  rw [zero_add] at z
  have m := d _ z
  rwa [i.version.periodic.sub_zsmul_eq n,j.version.periodic.sub_zsmul_eq n] at m

theorem continuous_unique {p q : ℝ → ℝ} (i : Continuous p) (j : Continuous q)
    (l : Periodic p) (k : Periodic q) (e : p =ᵐ[sliceVol] q) : p=q := by
  have a := Measure.eqOn_of_ae_eq e i.continuousOn j.continuousOn
    (by rw [interior_Ioc,closure_Ioo (by norm_num : (0:ℝ)≠1)];exact Ioc_subset_Icc_self)
  funext x
  obtain ⟨n,v,_⟩ := existsUnique_sub_zsmul_mem_Ioc zero_lt_one x 0
  rw [zero_add] at v
  have m := a v
  rwa [l.sub_zsmul_eq n,k.sub_zsmul_eq n] at m

end

/-! ## The stress is determined by the spatial derivative -/

section
open LengthGrowth ActualFlow ActualFlow.ForwardImmersion
open Evolution Evolution.Sequence Label Label.Geometry Frenet

variable {P ξ K M R ε c d t s m a b u v x y h k C T A D r z : ℝ} {p : Flow T K M}
open Function (rightLim)
open Planar
variable {F₀ F₁ F₂ F₃ P₁ P₂ Q₁ Q₂ : ℝ → ℝ}

structure Regular (m : ℝ) (F₁ F₂ P₁ P₂ : ℝ → ℝ) : Prop where
  mass : 0<m
  cx : Continuous P₁
  cy : Continuous P₂
  px : Periodic P₁
  py : Periodic P₂
  nz : ∀ᵐ x ∂sliceVol,0<N (P₁ x) (P₂ x)
  dx : ∀ x,0<N (P₁ x) (P₂ x) → HasDerivAt F₁ (m*invX (P₁ x) (P₂ x)) x
  dy : ∀ x,0<N (P₁ x) (P₂ x) → HasDerivAt F₂ (m*invY (P₁ x) (P₂ x)) x

namespace Regular
variable (e : Regular m F₁ F₂ P₁ P₂)
include e

theorem square (x) (p : 0<N (P₁ x) (P₂ x)) :
    N (deriv F₁ x) (deriv F₂ x)=m^2/N (P₁ x) (P₂ x) := by
  rw [(e.dx x p).deriv,(e.dy x p).deriv]
  unfold invX invY N at *
  field_simp

theorem invert (x) (p : 0<N (P₁ x) (P₂ x)) :
    P₁ x=m*invX (deriv F₁ x) (deriv F₂ x) ∧
    P₂ x=m*invY (deriv F₁ x) (deriv F₂ x) := by
  have h := e.mass
  unfold invX invY
  rw [e.square x p,(e.dx x p).deriv,(e.dy x p).deriv]
  unfold invX invY
  constructor <;> field_simp

theorem unique (d : Regular m F₁ F₂ Q₁ Q₂) : P₁=Q₁ ∧ P₂=Q₂ := by
  constructor
  · apply continuous_unique e.cx d.cx e.px d.px
    filter_upwards [e.nz,d.nz] with x i j
    exact (e.invert _ i).1.trans (d.invert _ j).1.symm
  · apply continuous_unique e.cy d.cy e.py d.py
    filter_upwards [e.nz,d.nz] with x i j
    exact (e.invert _ i).2.trans (d.invert _ j).2.symm

theorem norm (x) (p : 0<N (P₁ x) (P₂ x)) :
    rad (deriv F₁) (deriv F₂) x=m/rad P₁ P₂ x := by
  change √(N (deriv F₁ x) (deriv F₂ x))=m/√(N (P₁ x) (P₂ x))
  rw [e.square x p,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq e.mass.le]

end Regular
variable {ρ M₀ : ℕ → ℝ} {w : ∀ n,Axis K (ρ n) (M₀ n)}
variable {X₀ X₁ W₀ W₁ S₀ : ℕ → ℝ → ℝ} {f g l v₀ q u₁ : ℝ → ℝ}

theorem Column.right_derivative (c₀ : Column K D m ρ M₀ X₀ W₀ S₀ f g l)
    (a : Continuous l) (h : 0<l x) : HasDerivAt (rightLim f) (m*(g x/l x)) x := by
  apply (c₀.derivative h).congr_of_eventuallyEq
  filter_upwards [a.continuousAt.eventually (lt_mem_nhds h)] with y i
  exact (c₀.derivative i).continuousAt.continuousWithinAt.rightLim_eq

end

end LengthGrowth.LongChords.Recovery.Material.Zero

#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.BV.version
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.BV.version_ae
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.right_eq
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.continuous_unique
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Regular.unique
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Regular.invert
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Regular.norm
#print axioms LengthGrowth.LongChords.Recovery.Material.Zero.Column.right_derivative
