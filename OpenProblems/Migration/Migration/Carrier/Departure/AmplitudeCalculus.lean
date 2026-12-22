import Migration.Carrier.Departure.CurvedVariation
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Joint regularity gains with infinitely many amplitude derivatives -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Departure

section
namespace Strip
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {U : Set Parameters} {f g : Parameters → E} {b : Parameters → F}
  {m i : ℕ} {z : Parameters}

/-- First-coordinate differentiation, with the space variable held fixed. -/
def ampD (f : Parameters → E) (z : Parameters) :=
  deriv (fun a => f (a,z.2)) z.1

def Along (U : Set Parameters) (f g : Parameters → E) :=
  ∀ z ∈ U, HasDerivAt (fun a => f (a,z.2)) (g z) z.1

def Across (U : Set Parameters) (f g : Parameters → E) :=
  ∀ z ∈ U, HasDerivAt (fun x => f (z.1,x)) (g z) z.2

/-- Each amplitude derivative is jointly C^m, including the zeroth derivative. -/
structure Layers (m : ℕ) (U : Set Parameters) (f : Parameters → E) : Prop where
  smooth : ∀ i : ℕ, ContDiffOn ℝ m (ampD^[i] f) U
  next : ∀ i : ℕ, Along U (ampD^[i] f) (ampD^[i+1] f)

theorem Layers.base (h : Layers m U f) : ContDiffOn ℝ m f U := h.smooth 0

theorem Layers.shift (h : Layers m U f) : Layers m U (ampD f) :=
  ⟨fun i => h.smooth (i+1),fun i => h.next (i+1)⟩

theorem ampD_congr (o : IsOpen U) (e : EqOn f g U) : EqOn (ampD f) (ampD g) U := by
  intro z h
  apply Filter.EventuallyEq.deriv_eq
  have a : ContinuousAt (fun r => (r,z.2)) z.1 := continuousAt_id.prodMk continuousAt_const
  exact (a.eventually (o.mem_nhds h)).mono fun _ m => e m

theorem ampD_iter_congr (o : IsOpen U) (e : EqOn f g U) (i : ℕ) :
    EqOn (ampD^[i] f) (ampD^[i] g) U := by
  induction i with
  | zero => exact e
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ampD_congr o ih

theorem Along.congr (h : Along U f g) (o : IsOpen U)
    {f' g' : Parameters → E} (e : EqOn f' f U) (d : EqOn g' g U) : Along U f' g' := by
  intro z p
  rw [d p]
  apply (h z p).congr_of_eventuallyEq
  have a : ContinuousAt (fun r => (r,z.2)) z.1 := continuousAt_id.prodMk continuousAt_const
  exact (a.eventually (o.mem_nhds p)).mono fun _ m => e m

theorem Layers.congr (h : Layers m U f) (o : IsOpen U) (e : EqOn g f U) : Layers m U g :=
  ⟨fun i => (h.smooth i).congr (ampD_iter_congr o e i),
    fun i => (h.next i).congr o (ampD_iter_congr o e _) (ampD_iter_congr o e _)⟩

end Strip

end

/-! ## Building derivative bounds from explicit coefficient rows -/

section
namespace Strip
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {U : Set Parameters} {f g : Parameters → E} {b : Parameters → F}
  {m i : ℕ} {z : Parameters}

theorem iter_rows (o : IsOpen U) (d : ℕ → Parameters → E)
    (h : ∀ i, Along U (d i) (d (i+1))) (i : ℕ) :
    EqOn (ampD^[i] (d 0)) (d i) U := by
  induction i with
  | zero => exact (fun _ _ => rfl)
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (ampD_congr o ih).trans (fun z p => (h i z p).deriv)

theorem from_rows (o : IsOpen U) (d : ℕ → Parameters → E)
    (c : ∀ i, ContDiffOn ℝ m (d i) U) (h : ∀ i, Along U (d i) (d (i+1))) :
    Layers m U (d 0) := by
  have e := iter_rows o d h
  exact ⟨fun i => (c i).congr (e i),fun i => (h i).congr o (e i) (e _)⟩

theorem Layers.pair (a : Layers m U f) (d : Layers m U b) (o : IsOpen U) :
    Layers m U (fun z => (f z,b z)) :=
  from_rows o (fun i z => (ampD^[i] f z,ampD^[i] b z))
    (fun i => (a.smooth i).prodMk (d.smooth i))
    (fun i z p => (a.next i z p).prodMk (d.next i z p))

theorem Layers.prepend (o : IsOpen U) (c : ContDiffOn ℝ m f U)
    (d : Along U f g) (s : Layers m U g) : Layers m U f := by
  have a : Layers m U (ampD f) := s.congr o fun z p => (d z p).deriv
  constructor
  · rintro (_|i)
    · exact c
    exact a.smooth i
  rintro (_|i)
  · exact d.congr o (fun _ _ => rfl) (fun z p => (d z p).deriv)
  exact a.next i

theorem constant (m : ℕ) (o : IsOpen U) (v : E) : Layers m U (fun _ => v) := by
  let d (i : ℕ) (_ : Parameters) := if i = 0 then v else 0
  apply from_rows o d (fun i => contDiffOn_const)
  intro i z _
  simp only [d,Nat.succ_ne_zero,if_false]
  exact hasDerivAt_const _ _

theorem coordinates (m : ℕ) (o : IsOpen U) : Layers m U id := by
  apply Layers.prepend (g:=fun _ => ((1:ℝ),(0:ℝ))) o contDiffOn_id _ (constant m o _)
  intro z _
  exact (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)

end Strip

end

/-! ## Closure under smooth maps, without expanding the higher chain rule -/

section
namespace Strip
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {U : Set Parameters} {f g : Parameters → E} {b : Parameters → F}
  {m i : ℕ} {z : Parameters}

theorem map_order (o : IsOpen U) (h : Layers m U f)
    (H : E → F) (c : ∀ z ∈ U, ContDiffAt ℝ ∞ H (f z)) (i : ℕ) :
    ContDiffOn ℝ m (ampD^[i] (H ∘ f)) U ∧
      Along U (ampD^[i] (H ∘ f)) (ampD^[i+1] (H ∘ f)) := by
  induction i generalizing E with
  | zero =>
    refine ⟨fun z p => (((contDiffAt_infty.mp (c z p)) m).comp z
      (h.base.contDiffAt (o.mem_nhds p))).contDiffWithinAt,?_⟩
    intro z p
    have r := ((c z p).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      z.1 (f:=fun a => f (a,z.2)) (h.next 0 z p)
    exact r.differentiableAt.hasDerivAt
  | succ i ih =>
    let G (y : E × E) := fderiv ℝ H y.1 y.2
    let w (z : Parameters) := (f z,ampD f z)
    have l (z : Parameters) (p : z ∈ U) : ContDiffAt ℝ ∞ G (w z) :=
      (((c z p).fderiv_right (m:=∞) (by simp)).comp (w z) contDiffAt_fst).clm_apply
        contDiffAt_snd
    have e : EqOn (ampD (H ∘ f)) (G ∘ w) U := by
      intro z p
      exact (((c z p).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        z.1 (f:=fun a => f (a,z.2)) (h.next 0 z p)).deriv
    obtain ⟨a,b⟩ := ih (h.pair h.shift o) G l
    exact ⟨a.congr (ampD_iter_congr o e i),
      b.congr o (ampD_iter_congr o e i) (ampD_iter_congr o e (i+1))⟩

theorem Layers.map (h : Layers m U f) (o : IsOpen U)
    (H : E → F) (c : ∀ z ∈ U, ContDiffAt ℝ ∞ H (f z)) :
    Layers m U (H ∘ f) :=
  ⟨fun i => (map_order o h H c i).1,fun i => (map_order o h H c i).2⟩

theorem of_smooth (m : ℕ) (o : IsOpen U)
    (c : ∀ z ∈ U, ContDiffAt ℝ ∞ f z) : Layers m U f :=
  (coordinates m o).map o f c

end Strip

end

/-! ## One continuous spatial differentiation raises the joint regularity of every row -/

section
namespace Strip
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {U : Set Parameters} {f g : Parameters → E} {b : Parameters → F}
  {m i : ℕ} {z : Parameters}

open ContinuousLinearMap

theorem joint_step {u v : Parameters → E} (o : IsOpen U) (a : Along U f u) (b : Across U f v)
    (l : ContDiffOn ℝ m u U) (r : ContDiffOn ℝ m v U) :
    ContDiffOn ℝ (m+1 : ℕ) f U := by
  have c : ContDiffOn ℝ m (fun z => toSpanSingleton ℝ (u z)) U :=
    (contDiffOn_const (c:=ContinuousLinearMap.id ℝ ℝ)).smulRight l
  have e : ContDiffOn ℝ m (fun z => toSpanSingleton ℝ (v z)) U :=
    (contDiffOn_const (c:=ContinuousLinearMap.id ℝ ℝ)).smulRight r
  have h (z : Parameters) (p : z ∈ U) :
      HasFDerivAt f ((toSpanSingleton ℝ (u z)).coprod (toSpanSingleton ℝ (v z))) z := by
    apply HasStrictFDerivAt.hasFDerivAt
    apply hasStrictFDerivAt_uncurry_coprod (u:=z) (f:=fun y x => f (y,x))
      (f₁:=fun y x => toSpanSingleton ℝ (u (y,x))) (f₂:=fun y x => toSpanSingleton ℝ (v (y,x)))
    · filter_upwards [o.mem_nhds p] with w q
      exact (a w q).hasFDerivAt
    · filter_upwards [o.mem_nhds p] with w q
      exact (b w q).hasFDerivAt
    · exact c.continuousOn.continuousAt (o.mem_nhds p)
    exact e.continuousOn.continuousAt (o.mem_nhds p)
  rw [Nat.cast_add,Nat.cast_one,contDiffOn_succ_iff_fderiv_of_isOpen o]
  refine ⟨fun z p => (h z p).differentiableAt.differentiableWithinAt,by simp,?_⟩
  apply ((c.clm_comp (contDiffOn_const (c:=ContinuousLinearMap.fst ℝ ℝ ℝ))).add
    (e.clm_comp (contDiffOn_const (c:=ContinuousLinearMap.snd ℝ ℝ ℝ)))).congr
  exact fun z p => (h z p).fderiv

theorem Layers.gain (l : Layers m U f) (r : Layers m U g) (o : IsOpen U)
    (a : ∀ i : ℕ, Across U (ampD^[i] f) (ampD^[i] g)) :
    Layers (m+1) U f :=
  ⟨fun i => joint_step o (l.next i) (a i) (l.smooth _) (r.smooth i),l.next⟩

end Strip

end

end Departure

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Departure.Strip.Layers.congr
#print axioms MigrationGeometry.Carrier.Departure.Strip.from_rows
#print axioms MigrationGeometry.Carrier.Departure.Strip.Layers.pair
#print axioms MigrationGeometry.Carrier.Departure.Strip.Layers.map
#print axioms MigrationGeometry.Carrier.Departure.Strip.Layers.gain
