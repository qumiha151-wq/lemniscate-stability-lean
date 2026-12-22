import Migration.Carrier.ArcGauge.EqualEvolution

/-! # Embedded starts and strict separation in arclength coordinates -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace ArcGauge

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

variable (d : Immersion a b X) (h : t ∈ Icc a b) (r : ℝ)
include d h

theorem select_perimeter :
    Repeat.length (select (X t) r) = Repeat.length (X t) := by
  change lengthTo (select (X t) r) (2*π) = lengthTo (X t) (2*π)
  rw [select_length d h,stretch,mul_div_cancel₀ _ cycle_pos.ne']

theorem select_cell :
    select (X t) r '' cell = X t '' cell := by
  have p (γ : ℝ → ℂ) (k : Function.Periodic γ (2*π)) :
      γ '' cell = Set.range γ := by simpa only [cell,zero_add] using k.image_Icc cycle_pos 0
  rw [p _ (select_cycle d h _),p _ (d.closed _ h),same_set d h]

theorem select_top (ν : ℂ) :
    Gap.top ν (select (X t) r) = Gap.top ν (X t) := by
  rw [Gap.top,Gap.top,Set.image_comp,Set.image_comp,select_cell d h]

theorem select_bottom (ν : ℂ) :
    Gap.bottom ν (select (X t) r) = Gap.bottom ν (X t) := by
  rw [Gap.bottom,Gap.bottom,Set.image_comp,Set.image_comp,select_cell d h]

theorem parameter_strict : StrictMono (parameter (X t) r) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(parameter_d d h r x).deriv]
  exact inv_pos.mpr (coord_pos d h _)

theorem select_simple (k : Gap.Embedded (X t)) :
    Gap.Embedded (select (X t) r) := by
  have v := transport_immersion d (continuous_const (y:=r))
  apply (Gap.embedded_iff (select_cycle d h r) ((v.space h).of_le (by decide))).mpr
  refine ⟨v.speed t h,?_⟩
  have m := parameter_strict d h r
  have u : parameter (X t) r (2*π) = parameter (X t) r 0 + 2*π := by
    rw [parameter,parameter,add_comm (2*π),zero_add]
    exact point_shift d h r
  have f : MapsTo (parameter (X t) r) (Ico 0 (2*π))
      (Ico (parameter (X t) r 0) (parameter (X t) r 0 + 2*π)) :=
    fun _ z => ⟨m.monotone z.1,(m z.2).trans_eq u⟩
  intro x i y j e
  exact m.injective (k.simple _ (f i) (f j) e)

theorem select_window {ν : ℂ} {B δ : ℝ} (u : s ∈ Icc a b) (z : ℝ)
    (k : Gap.Window ν m B δ (X t) (X s)) :
    Gap.Window ν m B δ (select (X t) r) (select (X s) z) := by
  refine ⟨k.unit,select_simple d h r k.init,
    continuous_iff_continuousAt.mpr fun x => (select_d d u z x).continuousAt,?_,?_⟩
  · rw [select_top d h]
    exact k.low
  rw [select_perimeter d h,select_bottom d u]
  exact k.high

end

/-! ## Free passages and single segments in the new coordinates -/

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

variable {ν : ℂ} {B δ : ℝ}

/-- Strictly separated endpoints of an arclength evolution. -/
structure Transfer (ν : ℂ) (B a b κ : ℝ) (X : ℝ → ℝ → ℂ) : Prop where
  order : a < b
  flow : EqualFlow a b κ X
  margin : ∃ m δ, 0 < δ ∧ Gap.Window ν m B δ (X a) (X b)

theorem Transfer.ratio (h : Transfer ν B a b κ X) :
    B < Gap.gap ν (X a) (X b) / Repeat.length (X a) := by
  obtain ⟨_,_,p,k⟩ := h.margin
  exact k.ratio p.le

theorem lift_window {w : ℝ → ℝ} (d : Immersion a b X) (p : a < b)
    (q : EqualFlow a b κ (transport X w)) (k : Gap.Window ν m B δ (X a) (X b))
    (j : 0 < δ) : Transfer ν B a b κ (transport X w) :=
  ⟨p,q,m,δ,j,select_window d (left_mem_Icc.mpr p.le) (w a)
    (right_mem_Icc.mpr p.le) (w b) k⟩

theorem free_transfer (d : Passage ν B a c b X) :
    ∃ Y, Y a = select (X a) 0 ∧ Repeat.length (Y a) = Repeat.length (X a) ∧
      (∀ t ∈ Icc a b, Set.range (Y t) = Set.range (X t)) ∧ Transfer ν B a b 0 Y := by
  have m := d.pieces
  have p := (m.before.trans m.after).trans m.later
  obtain ⟨w,r,_,q⟩ := equal_across m
  obtain ⟨_,_,j,k⟩ := d.margin
  exact ⟨transport X w,by rw [transport,r],
    select_perimeter m.immersion (left_mem_Icc.mpr p.le) _,
    fun _ h => same_set m.immersion h _,lift_window m.immersion p q k j⟩

theorem segment_transfer (d : Segment a b κ X) (p : a < b)
    (k : Gap.Window ν m B δ (X a) (X b)) (j : 0 < δ) :
    ∃ Y, Y a = select (X a) 0 ∧ Transfer ν B a b κ Y := by
  obtain ⟨w,r,_,q⟩ := equal_segment d p
  exact ⟨transport X w,by rw [transport,r],lift_window d.immersion p q k j⟩

end

end ArcGauge

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.ArcGauge.select_window
#print axioms MigrationGeometry.Carrier.ArcGauge.select_perimeter
#print axioms MigrationGeometry.Carrier.ArcGauge.free_transfer
#print axioms MigrationGeometry.Carrier.ArcGauge.segment_transfer
#print axioms MigrationGeometry.Carrier.ArcGauge.Transfer.ratio
