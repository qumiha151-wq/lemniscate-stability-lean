import Migration.Carrier.Release.TestRegular

/-! # Smooth division by both the release amplitude and the inverse period -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Release

section
open Departure Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e r z t y x : ℝ}
  (D : Branch) (d : RegularOn Y J) (w : Modulation.Cyclic Y)

variable (h : Control Y J δ) {q : Room}


abbrev TestFunction := Room → Fields → ℝ

/-- A probe smooth in the cell parameters and in arbitrary increments. -/
structure SmoothTest (J : Set ℝ) (δ : ℝ) (L : TestFunction) : Prop where
  reg : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {i : E}
    {F : E → Room} {G : E → Fields}, ContDiffAt ℝ ∞ F i → ContDiffAt ℝ ∞ G i →
    (F i).1 ∈ block J δ → ContDiffAt ℝ ∞ (fun z => L (F z) (G z)) i
  fast : ∀ q p, L (q+fastPeriod) p = L q p
  slow : ∀ q p, L (q+slowPeriod) p = L q p

include h w in
theorem probe_test : SmoothTest J δ (probe Y) :=
  ⟨fun a b m => probe_at w h a b m,probe_fast Y,probe_slow w⟩

variable {L : TestFunction} (j : SmoothTest J δ L)

def sizeAt (q : Room) := q.1.2.1^2 * q.1.2.2.1^2

def addTest (D : Branch) (Y : ℝ → ℝ → ℂ) (L : TestFunction) (p : ℝ × Room) :=
  L p.2 ((p.1:ℂ) • jetFields (height D Y) p.2)

def response (D : Branch) (Y : ℝ → ℝ → ℂ) (L : TestFunction) (q : Room) :=
  Segment.quotient (addTest D Y L) (sizeAt q,q)

def diffTest (D : Branch) (Y : ℝ → ℝ → ℂ) (L : TestFunction) (q : Room) :=
  L q ((sizeAt q:ℂ) • jetFields (height D Y) q) - L q 0

include h w j
theorem addTest_good (p : q.1 ∈ block J δ) (s : ℝ) :
    Segment.Good (addTest D Y L) (s,q) := by
  intro t _
  have i : ContDiffAt ℝ ∞ (fun u : ℝ × Room => u) (t*s,q) := contDiffAt_id
  have hj := ((height_pattern D h.base w δ).fields.reg q p).comp (t*s,q) i.snd
  have a := (castC i.fst).smul hj
  exact j.reg i.snd a p

theorem diffTest_eq (p : q.1 ∈ block J δ) :
    diffTest D Y L q = sizeAt q * response D Y L q := by
  have f := (addTest_good D w h j p (sizeAt q)).factor
  simpa only [diffTest,response,addTest,Complex.ofReal_zero,zero_smul,smul_eq_mul] using f

theorem addTest_fast : Function.Periodic (addTest D Y L) (0,fastPeriod) := by
  rintro ⟨s,q⟩
  simp only [addTest,Prod.mk_add_mk,add_zero,(height_pattern D h.base w δ).fields.fast q,
    j.fast]

theorem addTest_slow : Function.Periodic (addTest D Y L) (0,slowPeriod) := by
  rintro ⟨s,q⟩
  simp only [addTest,Prod.mk_add_mk,add_zero,(height_pattern D h.base w δ).fields.slow q,
    j.slow]

theorem response_pattern : Pattern J δ (response D Y L) := by
  constructor
  · intro z p
    have i : ContDiffAt ℝ ∞ (fun u : Room => u) z := contDiffAt_id
    have f : ContDiffAt ℝ ∞ sizeAt z :=
      (i.fst.snd.fst.pow 2).mul (i.fst.snd.snd.fst.pow 2)
    have a := (addTest_good D w h j p (sizeAt z)).smooth.comp z (f:=fun u => (sizeAt u,u)) (f.prodMk i)
    exact a
  · intro z
    have e : sizeAt (z+fastPeriod) = sizeAt z := by
      simp only [sizeAt,Prod.fst_add,show fastPeriod.1 = 0 from rfl,add_zero]
    unfold response
    rw [e]
    simpa only [Prod.mk_add_mk,add_zero] using
      shift_quotient (addTest_fast D w h j) (sizeAt z,z)
  · intro z
    have e : sizeAt (z+slowPeriod) = sizeAt z := by
      simp only [sizeAt,Prod.fst_add,show slowPeriod.1 = 0 from rfl,add_zero]
    unfold response
    rw [e]
    simpa only [Prod.mk_add_mk,add_zero] using
      shift_quotient (addTest_slow D w h j) (sizeAt z,z)

end

/-! ## Removing the frozen response by a smooth divided difference -/

section
open Departure Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e r z t y x : ℝ}
  (D : Branch) (d : RegularOn Y J) (w : Modulation.Cyclic Y)

variable {F : Room → ℝ} (a : Pattern J δ F) {q : Room}

def changed (F : Room → ℝ) (p : ℝ × Room) := F ((p.1,p.2.1.2),p.2.2)
def divided (F : Room → ℝ) (q : Room) := Segment.quotient (changed F) (q.1.1,q)

theorem shrink_mem (p : e ∈ Icc (-δ) δ) (l : t ∈ Segment.unit) :
    t*e ∈ Icc (-δ) δ := by
  apply abs_le.mp
  rw [abs_mul,abs_of_nonneg l.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) l.2).trans (abs_le.mpr p)

include a

theorem changed_good (p : q.1 ∈ block J δ) : Segment.Good (changed F) (q.1.1,q) := by
  intro t l
  have i : ContDiffAt ℝ ∞ (fun u : ℝ × Room => u) (t*q.1.1,q) := contDiffAt_id
  have z := a.reg ((t*q.1.1,q.1.2),q.2) ⟨shrink_mem p.1 l,p.2⟩
  exact z.comp (t*q.1.1,q) (f:=fun u => ((u.1,u.2.1.2),u.2.2))
    ((i.fst.prodMk i.snd.fst.snd).prodMk i.snd.snd)

theorem divided_factor (p : q.1 ∈ block J δ) :
    F q - F ((0,q.1.2),q.2) = q.1.1 * divided F q := by
  simpa only [divided,changed,Prod.mk.eta,smul_eq_mul] using (changed_good a p).factor

theorem divided_pattern : Pattern J δ (divided F) := by
  constructor
  · intro q p
    have i : ContDiffAt ℝ ∞ (fun u : Room => u) q := contDiffAt_id
    exact (changed_good a p).smooth.comp q (f:=fun u => (u.1.1,u)) (i.fst.fst.prodMk i)
  · have f : Function.Periodic (changed F) (0,fastPeriod) := by
      rintro ⟨s,q⟩
      simpa [changed,fastPeriod] using a.fast ((s,q.1.2),q.2)
    intro q
    simpa only [divided,Prod.mk_add_mk,Prod.fst_add,show fastPeriod.1 = 0 from rfl,
      add_zero,Prod.fst_zero] using shift_quotient f (q.1.1,q)
  · have f : Function.Periodic (changed F) (0,slowPeriod) := by
      rintro ⟨s,q⟩
      simpa [changed,slowPeriod] using a.slow ((s,q.1.2),q.2)
    intro q
    simpa only [divided,Prod.mk_add_mk,Prod.fst_add,show slowPeriod.1 = 0 from rfl,
      add_zero,Prod.fst_zero] using shift_quotient f (q.1.1,q)

theorem Pattern.complex : Pattern J δ (fun z => (F z : ℂ)) :=
  ⟨fun q p => castC (a.reg q p),fun q => congrArg Complex.ofReal (a.fast q),
    fun q => congrArg Complex.ofReal (a.slow q)⟩

end

/-! ## The two factors commute with freezing the slow variables -/

section
open Departure Modulation
variable {Y : ℝ → ℝ → ℂ} {J : Set ℝ} {δ e r z t y x : ℝ}
  (D : Branch) (d : RegularOn Y J) (w : Modulation.Cyclic Y)

variable (h : Control Y J δ) {q : Room}

variable {u v : ℝ}

include d w in
theorem frozen_diffTest (s : |r| ≤ 1/4) (p : u ∈ J) (l : t ≤ 0) (v x : ℝ) :
    diffTest D Y (probe Y) ((0,r,window t,u),v,x) = 0 := by
  simp only [diffTest,sizeAt,probe_zero,add_zero]
  exact sub_eq_zero.mpr (frozen_test D d w s p l v x)

variable {L : TestFunction} (j : SmoothTest J δ L)

include h w j in
theorem double_factor (s : |r| ≤ 1/4) (l : t ≤ 0) (p : slowTime e t ∈ J)
    (a : e ∈ Icc (-δ) δ) (x : ℝ)
    (zero : diffTest D Y L ((0,r,window t,slowTime e t),e*x,x) = 0) :
    diffTest D Y L (node e r t x) =
      e * (r^2*window t^2) * divided (response D Y L) (node e r t x) := by
  let q := node e r t x
  let f : Room := ((0,q.1.2),q.2)
  have b : q.1 ∈ block J δ := in_block s a l p x
  have c : f.1 ∈ block J δ := ⟨⟨neg_nonpos.mpr h.pos.le,h.pos.le⟩,b.2⟩
  have z : diffTest D Y L f = 0 := zero
  have n : sizeAt q * response D Y L f = 0 := (diffTest_eq D w h j (q:=f) c).symm.trans z
  have m := divided_factor (response_pattern D w h j) (q:=q) b
  change diffTest D Y L q = q.1.1 * sizeAt q * divided (response D Y L) q
  rw [diffTest_eq D w h j b]
  calc
    _ = sizeAt q * (response D Y L q - response D Y L f) := by rw [mul_sub,n,sub_zero]
    _ = _ := by rw [show response D Y L q - response D Y L f = _ from m]; ring

def changeKernel (D : Branch) (Y : ℝ → ℝ → ℂ) (L : TestFunction) (q : Room) :=
  (divided (response D Y L) q : ℂ)

include h w j in
theorem change_pattern : Pattern J δ (changeKernel D Y L) :=
  (divided_pattern (response_pattern D w h j)).complex

end

end Release

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Release.diffTest_eq
#print axioms MigrationGeometry.Carrier.Release.response_pattern
#print axioms MigrationGeometry.Carrier.Release.divided_pattern
#print axioms MigrationGeometry.Carrier.Release.divided_factor
#print axioms MigrationGeometry.Carrier.Release.frozen_diffTest
#print axioms MigrationGeometry.Carrier.Release.double_factor
#print axioms MigrationGeometry.Carrier.Release.change_pattern
