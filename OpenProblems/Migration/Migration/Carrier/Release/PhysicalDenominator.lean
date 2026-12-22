import Migration.Carrier.Release.LocalizedDefect

/-! # Smooth extension and cancellation of the normalized geometric defect -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Release

section
open Modulation Wiener.Polynomial
variable {ζ u : ℂ} {r : ℝ} {q : Fields}

def padded (ζ u : ℂ) := square u + smoothTransition (1 - 4 * square (u * ζ⁻¹))

def rawTest (x : ℝ) (ζ : ℂ) (r : ℝ) (q : Fields) :=
  (√(padded ζ q.1)^9*r)⁻¹ * Wiener.Polynomial.clear x q

theorem padded_pos (ζ u : ℂ) : 0 < padded ζ u := by
  by_cases a : u = 0
  · rw [a]
    simp only [padded,square,zero_mul,norm_zero,zero_pow (by decide : 2 ≠ 0),
      mul_zero,sub_zero,smoothTransition.one_of_one_le le_rfl,zero_add,zero_lt_one]
  exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr a) _) (smoothTransition.nonneg _)

theorem relative_lower (d : ζ ≠ 0) (l : ‖(u-ζ)*ζ⁻¹‖ ≤ 1/2) : 1/2 ≤ ‖u*ζ⁻¹‖ := by
  rw [sub_mul,mul_inv_cancel₀ d, norm_sub_rev] at l
  have e := (norm_sub_norm_le (1:ℂ) (u*ζ⁻¹)).trans l
  rw [norm_one] at e
  linarith

theorem relative_ne (d : ζ ≠ 0) (l : ‖(u-ζ)*ζ⁻¹‖ ≤ 1/2) : u ≠ 0 := by
  have a := relative_lower d l
  rintro rfl
  norm_num at a

theorem raw_eq (d : ζ ≠ 0) (l : ‖(q.1-ζ)*ζ⁻¹‖ ≤ 1/2) (x r : ℝ) :
    rawTest x ζ r q = test x q.1 r q := by
  have a := relative_lower d l
  have b : 1 - 4 * square (q.1 * ζ⁻¹) ≤ 0 := by
    unfold square
    nlinarith
  rw [rawTest,padded,smoothTransition.zero_of_nonpos b,add_zero,square,
    Real.sqrt_sq (norm_nonneg _),test,scale,factor_self,mul_one]

theorem raw_fast (ζ : ℂ) (r : ℝ) (q : Fields) :
    Function.Periodic (fun x => rawTest x ζ r q) (2*π) := by
  intro x
  simp only [rawTest,Wiener.Polynomial.clear,transverse,Wiener.Polynomial.cubic,T_period x,k_period x]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {y : E}
  {z a : E → ℂ} {x t : E → ℝ} {p : E → Fields}

theorem padded_at (d : ContDiffAt ℝ ∞ z y) (v : ContDiffAt ℝ ∞ a y) (n : z y ≠ 0) :
    ContDiffAt ℝ ∞ (fun w => padded (z w) (a w)) y := by
  have j : ContDiffAt ℝ ∞ (fun w => 1 - 4 * square (a w * (z w)⁻¹)) y :=
    contDiffAt_const.sub (contDiffAt_const.mul (square_at (v.mul (d.inv n))))
  have m : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  exact (square_at v).add (m.contDiffAt.comp y j)

theorem raw_at (h : ContDiffAt ℝ ∞ x y) (d : ContDiffAt ℝ ∞ z y)
    (g : ContDiffAt ℝ ∞ t y) (f : ContDiffAt ℝ ∞ p y) (n : z y ≠ 0) (l : t y ≠ 0) :
    ContDiffAt ℝ ∞ (fun i => rawTest (x i) (z i) (t i) (p i)) y := by
  have a := padded_pos (z y) (p y).1
  have b := ((padded_at d f.fst n).sqrt a.ne').pow 9
  exact ((b.mul g).inv (mul_ne_zero (pow_ne_zero 9 (Real.sqrt_pos_of_pos a).ne') l)).mul
    (clear_at h f)

end

/-! ## The physical test on the moving cell family -/

section
open Departure Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e r z t y x : ℝ}
  (D : Branch) (d : RegularOn Y J) (w : Modulation.Cyclic Y)

variable (h : Control Y J δ) {q : Room}

def physicalTest (Y : ℝ → ℝ → ℂ) (q : Room) (p : Fields) :=
  rawTest q.2.2 (Modulation.factor Y (cellAt q)) ‖(Modulation.sample Y (cellAt q)).z‖
    (expanded Y (cellAt q) + p)

include h w in
theorem physicalTest_at {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {i : E}
    {F : E → Room} {G : E → Fields} (u : ContDiffAt ℝ ∞ F i) (v : ContDiffAt ℝ ∞ G i)
    (m : (F i).1 ∈ block J δ) : ContDiffAt ℝ ∞ (fun z => physicalTest Y (F z) (G z)) i := by
  have c := (cell_at _).comp i u
  have f : (cellAt (F i)).2.2.1 ∈ J := m.2.2.2
  have a := h.base.sample_smooth (p:=cellAt (F i)) f
  have n : (Modulation.sample Y (cellAt (F i))).z ≠ 0 := h.base.regular _ f _
  have k : ContDiffAt ℝ ∞ (fun x : CellPoint => x.1) (cellAt (F i)) := contDiffAt_id.fst
  have a₁ := (a.value k).comp i c
  have a₂ := (a.z.norm ℝ n).comp i c
  have a₃ := ((expanded_at h.base f).comp i c).add v
  exact raw_at u.snd.snd a₁ a₂ a₃
    (h.full w (p:=cellAt (F i)) ⟨m.1,f⟩) (norm_ne_zero_iff.mpr n)

theorem physicalTest_zero (Y : ℝ → ℝ → ℂ) (u v x : ℝ) (p : Fields) :
    physicalTest Y ((0,r,z,u),v,x) p =
      rawTest x (da Y u v) ‖da Y u v‖ (frozen (da Y u v) + p) := by
  simp only [physicalTest,cellAt,factor_zero,expanded,
    Scale.split_fields,zero_smul,add_zero]
  rfl

theorem physicalTest_fast (Y : ℝ → ℝ → ℂ) (q : Room) (p : Fields) :
    physicalTest Y (q+fastPeriod) p = physicalTest Y q p := by
  rcases q with ⟨⟨e,r,z,u⟩,v,x⟩
  have b : Modulation.sample Y (e,x+2*π,u,v) = Modulation.sample Y (e,x,u,v) :=
    sample_fast Y e u v x
  simp only [physicalTest,fastPeriod,Prod.mk_add_mk,add_zero,cellAt,
    Modulation.factor,expanded,b]
  exact raw_fast _ _ _ _

include w in
theorem physicalTest_slow (q : Room) (p : Fields) :
    physicalTest Y (q+slowPeriod) p = physicalTest Y q p := by
  rcases q with ⟨⟨e,r,z,u⟩,v,x⟩
  have b : Modulation.sample Y (e,x,u,v+2*π) = Modulation.sample Y (e,x,u,v) :=
    w.sample_slow e x u v
  simp only [physicalTest,slowPeriod,Prod.mk_add_mk,add_zero,cellAt,
    Modulation.factor,expanded,b]


include h w in
theorem physical_smooth : SmoothTest J δ (physicalTest Y) :=
  ⟨fun a b m => physicalTest_at w h a b m,physicalTest_fast Y,physicalTest_slow w⟩

end

/-! ## Cancellation for the unmodified geometric equation -/

section
open Departure Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e r z t y x : ℝ}
  (D : Branch) (d : RegularOn Y J) (w : Modulation.Cyclic Y)

variable {ζ : ℂ}

theorem raw_closed (n : ζ ≠ 0) (x : ℝ) (q : Fields)
    (c : ‖q.1-1‖ ≤ 1/18) (l : Modulation.law x q = 0) :
    rawTest x ζ ‖ζ‖ (rescale ζ q) = 0 := by
  have v : ‖((rescale ζ q).1-ζ)*ζ⁻¹‖ ≤ 1/2 := by
    rw [show ((rescale ζ q).1-ζ)*ζ⁻¹ = q.1-1 by
      simp only [rescale]
      field_simp]
    exact c.trans (by norm_num)
  have u := (relative_ne n v)
  rw [raw_eq n v,Wiener.Polynomial.at_base _ _ u,law_rescale n,l,mul_zero]

theorem raw_background (n : ζ ≠ 0) (x : ℝ) :
    rawTest x ζ ‖ζ‖ (frozen ζ) = 0 := by
  rw [raw_eq n (by simp [frozen])]
  exact baseline n x

theorem raw_fixed (s : |r| ≤ 1/4) (n : ζ ≠ 0) (l : t ≤ 0) (x : ℝ) :
    rawTest x ζ ‖ζ‖ (frozen ζ + fields (fixedMotion D ζ r) t x) = 0 := by
  let a := Branch.run r (speedScale ζ*t)
  have p : a ∈ Strip.band := Branch.run_band s
    (mul_nonpos_of_nonneg_of_nonpos (speedScale_pos n).le l)
  rw [fixed_fields D s n l]
  exact raw_closed n x (frameData x (D.data (a,x)))
    (D.checked (a,x) (Strip.mem p x)).1 (D.geometric (a,x) (Strip.mem p x)).2

include d w in
theorem physical_zero (s : |r| ≤ 1/4) (l : t ≤ 0) {u : ℝ} (p : u ∈ J) (v x : ℝ) :
    diffTest D Y (physicalTest Y) ((0,r,window t,u),v,x) = 0 := by
  have n := d.regular u p v
  simp only [diffTest,sizeAt,physicalTest_zero,add_zero,raw_background n]
  rw [show ((r^2*window t^2:ℝ):ℂ) = coeffTime r t from rfl,
    freeze_fields D d w s p l v x,raw_fixed D s n l,sub_zero]

end

end Release

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Release.padded_pos
#print axioms MigrationGeometry.Carrier.Release.raw_eq
#print axioms MigrationGeometry.Carrier.Release.raw_at
#print axioms MigrationGeometry.Carrier.Release.physical_smooth
#print axioms MigrationGeometry.Carrier.Release.physical_zero
