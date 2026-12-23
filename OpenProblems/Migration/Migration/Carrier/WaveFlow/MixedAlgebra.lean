import Migration.Carrier.WaveFlow.DecayingTerms

/-! # Spatial and step derivatives preserve the weighted estimates -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace WaveFlow

section
namespace Slow
namespace Time
open Frequency
open scoped BoundedContinuousFunction
open Axis
variable {b : Box} {z : Space} {f g : Fn} {r : ℝ}

def timesOne (f g : Fn) : Fn := g + f*g

def invChange (f g : Fn) : Fn :=
  scale (fun _ => -2) (timesOne (invSq f) (timesOne (invSq f) (f*g)))

theorem inv_rule {u : ℝ → ℝ} {v x : ℝ} (d : HasDerivAt u v x) :
    HasDerivAt (fun y => (1+u y^2)⁻¹-1)
      (-2*((1+u x^2)⁻¹)^2*(u x*v)) x := by
  apply ((((d.pow 2).const_add 1).inv (by simp only [Pi.pow_apply]; positivity)).sub_const 1).congr_deriv
  norm_num
  ring

theorem invChange_eq (f g : Fn) (z : Space) (r : ℝ) :
    invChange f g z r = -2*((1+f z r^2)⁻¹)^2*(f z r*g z r) := by
  simp only [invChange,timesOne,scale,invSq,Pi.add_apply,Pi.mul_apply]
  ring

theorem Basic.product (a : Basic b f) (d : Basic b g) : Basic b (timesOne f g) :=
  d.add (a.mul d)

theorem Basic.reciprocal (a : Basic b f) (d : Basic b g) : Basic b (invChange f g) :=
  .scale contDiff_const (a.invSq.product (a.invSq.product (a.mul d)))

theorem Basic.neg (a : Basic b f) : Basic b (-f) :=
  (Basic.scale (c:=fun _ => -1) contDiff_const a).congr fun _ _ _ _ => by
    simp [Time.scale]

theorem Basic.sub (a : Basic b f) (d : Basic b g) : Basic b (f-g) := by
  rw [sub_eq_add_neg]
  exact a.add d.neg

def fixedPoint (y : Point) : Point := (y.1,0,y.2.2)

theorem fixed_smooth : ContDiff ℝ ∞ fixedPoint :=
  contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd.snd)

theorem Basic.fixed (h : Basic b f) : Basic b (freeze f) := by
  induction h with
  | @wave j F d =>
    have q : Small b.K b.δ (F ∘ fixedPoint) :=
      ⟨fun l hl h _ y hy => (d.smooth l hl 0 (by simp) y hy).comp (l,h,y) (f:=fixedPoint) fixed_smooth.contDiffAt,
       fun _ _ => d.zero _ _⟩
    exact .wave j q
  | add _ _ m n => exact m.add n
  | mul _ _ m n => exact m.mul n
  | scale d _ m => exact .scale (d.comp fixed_smooth) m
  | invSq _ m => exact m.invSq
  | congr _ e m => exact m.congr fun z i => e _ (Box.at_zero i)

def direction : Axis → Point
  | fast => 0
  | slow => (0,0,1)
  | Axis.step => (0,1,0)

def changeCoeff (a : Axis) (c : Point → ℝ) (z : Point) := fderiv ℝ c z (direction a)

theorem changeCoeff_smooth {c : Point → ℝ} (d : ContDiff ℝ ∞ c) (a : Axis) :
    ContDiff ℝ ∞ (changeCoeff a c) :=
  (d.fderiv_right (by simp)).clm_apply contDiff_const

theorem changeCoeff_deriv {c : Point → ℝ} (d : ContDiff ℝ ∞ c) (a : Axis) (z : Space) :
    HasDerivAt (fun y => c (a.move z y).1) (changeCoeff a c z.1) (a.coord z) := by
  have q := (d.differentiable (by simp) z.1).hasFDerivAt
  cases a with
  | fast =>
    rw [changeCoeff,direction,map_zero]
    exact hasDerivAt_const z.2 (c z.1)
  | slow => exact q.comp_hasDerivAt _ ((hasDerivAt_const _ z.1.1).prodMk
      ((hasDerivAt_const _ z.1.2.1).prodMk (hasDerivAt_id' _)))
  | step => exact q.comp_hasDerivAt _ ((hasDerivAt_const _ z.1.1).prodMk
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ z.1.2.2)))

end Time
end Slow

end

/-! ## Arbitrary iterates in the fast, slow and step directions retain the weighted bound -/

section
namespace Slow
namespace Time
open Frequency
open scoped BoundedContinuousFunction
open Axis
variable {b : Box} {z : Space} {f g : Fn} {r : ℝ}

def Partial (b : Box) (a : Axis) (f g : Fn) : Prop :=
  ∀ z, b.inside z → ∀ r : ℝ, r≤0 →
    HasDerivAt (fun y => f (a.move z y) r) (g z r) (a.coord z)

theorem atom_derivatives {F : Field} (u : Small b.K b.δ F) (j : ℕ) :
    Partial b Axis.fast (atom j F) (atom (j+1) F) ∧
    Partial b Axis.slow (atom j F) (atom j (ds F)) ∧
    Partial b Axis.step (atom j F) (atom j (dh F)) := by
  refine ⟨fun z _ r _ => jet_deriv j (-r) z.2 (F z.1),?_,?_⟩
  · intro z e r _
    exact (jet j (-r) z.2).hasFDerivAt.comp_hasDerivAt _
      (s_partial ((Box.smooth e u).differentiableAt (by simp))).differentiableAt.hasDerivAt
  · intro z e r _
    exact (jet j (-r) z.2).hasFDerivAt.comp_hasDerivAt _
      (h_partial ((Box.smooth e u).differentiableAt (by simp))).differentiableAt.hasDerivAt

theorem Basic.has_partial (h : Basic b f) (i : Axis) :
    ∃ g, Basic b g ∧ Partial b i f g := by
  induction h with
  | wave j d =>
    obtain ⟨x,y,z⟩ := atom_derivatives d j
    cases i with
    | fast => exact ⟨_,.wave _ d,x⟩
    | slow => exact ⟨_,.wave _ d.sdiff,y⟩
    | step => exact ⟨_,.wave _ d.hdiff,z⟩
  | add _ _ a c =>
    obtain ⟨_,u,v⟩ := a
    obtain ⟨_,m,n⟩ := c
    exact ⟨_,u.add m,fun z e r k => (v z e r k).add (n z e r k)⟩
  | mul a c ha hc =>
    obtain ⟨_,u,v⟩ := ha
    obtain ⟨_,m,n⟩ := hc
    refine ⟨_,(u.mul c).add (a.mul m),fun z e r k => ?_⟩
    apply ((v z e r k).mul (n z e r k)).congr_deriv
    rw [Axis.center]
    rfl
  | scale a c hc =>
    obtain ⟨_,m,n⟩ := hc
    refine ⟨_,(c.scale (changeCoeff_smooth a i)).add (m.scale a),fun z e r k => ?_⟩
    apply ((changeCoeff_deriv a i z).mul (n z e r k)).congr_deriv
    rw [Axis.center]
    rfl
  | invSq a h =>
    obtain ⟨_,m,n⟩ := h
    refine ⟨_,a.reciprocal m,fun z e r k => ?_⟩
    rw [invChange_eq]
    apply (inv_rule (n z e r k)).congr_deriv
    rw [Axis.center]
  | congr _ a h =>
    obtain ⟨g,m,n⟩ := h
    refine ⟨g,m,fun z e r k => (n z e r k).congr_of_eventuallyEq ?_⟩
    exact (i.near e).mono fun y hy => (a _ hy r k).symm

theorem Basic.diff (h : Basic b f) (i : Axis) : Basic b (i.diff f) := by
  obtain ⟨_,m,n⟩ := h.has_partial i
  exact m.congr fun z e r k => (n z e r k).deriv.symm

theorem Basic.partial_rule (h : Basic b f) (i : Axis) : Partial b i f (i.diff f) := by
  obtain ⟨_,_,n⟩ := h.has_partial i
  exact fun z e r k => (n z e r k).differentiableAt.hasDerivAt

end Time
end Slow

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Time.Basic.fixed
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Time.changeCoeff_deriv
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Time.Basic.diff
#print axioms MigrationGeometry.Carrier.WaveFlow.Slow.Time.Basic.partial_rule
