import Migration.Drift.Modes

/-! Construction of both evolutions for all finite profiles. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Drift
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open MeasureTheory Real
open scoped Interval

namespace Profile

variable {ι : Type*} [Fintype ι] (p : ι → Mode)

def graph (t s x : ℝ) := ∑ i, (p i).graph t s x
def u (t s x : ℝ) := ∑ i, (p i).u t s x
def ux (t s x : ℝ) := ∑ i, (p i).ux t s x
def uxx (t s x : ℝ) := ∑ i, (p i).uxx t s x
def uxxx (t s x : ℝ) := ∑ i, (p i).uxxx t s x
def u4 (t s x : ℝ) := ∑ i, (p i).u4 t s x
def z (t x : ℝ) := ∑ i, (p i).z t x
def v (t x : ℝ) := ∑ i, ∑ j, (p i).v (p j) t x
def vx (t x : ℝ) := ∑ i, ∑ j, (p i).vx (p j) t x
def vxx (t x : ℝ) := ∑ i, ∑ j, (p i).vxx (p j) t x

def off := ∑ i, (p i).scale
def diag := ∑ i, ∑ j, (p i).joint (p j)
def bound := off p + diag p

theorem off_nn : 0 ≤ off p := Finset.sum_nonneg fun i _ => (p i).scale_nn

theorem diag_nn : 0 ≤ diag p :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (p i).joint_nn (p j)

theorem cap : off p ≤ bound p := le_add_of_nonneg_right (diag_nn p)

theorem other : diag p ≤ bound p := le_add_of_nonneg_left (off_nn p)

theorem bu (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) (x : ℝ) :
    |u p t s x| ≤ bound p * exp (-t) * exp (-s) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => (p i).bu ht hs x
  rw [← Finset.sum_mul,← Finset.sum_mul] at h
  exact ((Finset.abs_sum_le_sum_abs _ _).trans h).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (cap p) (Real.exp_pos _).le) (Real.exp_pos _).le)

theorem bxx (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) (x : ℝ) :
    |uxx p t s x| ≤ bound p :=
  (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => (p i).bxx ht hs x).trans (cap p))

theorem b4 (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) (x : ℝ) :
    |u4 p t s x| ≤ bound p :=
  (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => (p i).b4 ht hs x).trans (cap p))

theorem bv (t : ℝ) (ht : 0 ≤ t) (x : ℝ) :
    |v p t x| ≤ bound p :=
  (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
        fun j _ => (p i).bv (p j) ht x)).trans (other p))

end Profile

end

section

open MeasureTheory Real
open scoped Interval

namespace Profile

variable {ι : Type*} [Fintype ι] (p : ι → Mode)

theorem initial (x : ℝ) :
    graph p 0 0 x = ∑ i, (p i).a * cos ((p i).w * x + (p i).θ) := by
  simp [graph,Mode.graph,Mode.amp,Mode.angle]

theorem graph_x (t x : ℝ) : HasDerivAt (graph p t 0) (z p t x) x :=
  HasDerivAt.fun_sum fun i _ => (p i).graph_x t x

theorem spatial (t s : ℝ) :
    Spatial (2*π) (u p t s) (ux p t s) (uxx p t s) (uxxx p t s) (u4 p t s) := by
  have h (i : ι) := (p i).spatial t s
  exact ⟨fun x => HasDerivAt.fun_sum fun i _ => (h i).d0 x,
    fun x => HasDerivAt.fun_sum fun i _ => (h i).d1 x,
    fun x => HasDerivAt.fun_sum fun i _ => (h i).d2 x,
    fun x => HasDerivAt.fun_sum fun i _ => (h i).d3 x,
    continuous_finsetSum _ fun i _ => (h i).c4,
    Finset.sum_congr rfl fun i _ => (h i).p0,
    Finset.sum_congr rfl fun i _ => (h i).p1,
    Finset.sum_congr rfl fun i _ => (h i).p2,
    Finset.sum_congr rfl fun i _ => (h i).p3⟩

theorem slice (t : ℝ) :
    DensitySlice (2*π) (u p t 0) (z p t) (v p t) (vx p t) (vxx p t) := by
  refine ⟨fun x => HasDerivAt.fun_sum fun i _ => (p i).z_x t x,
    fun x => HasDerivAt.fun_sum fun i _ =>
      HasDerivAt.fun_sum fun j _ => (p i).v_x (p j) t x,
    fun x => HasDerivAt.fun_sum fun i _ =>
      HasDerivAt.fun_sum fun j _ => (p i).vx_x (p j) t x,?_,?_,?_,?_⟩
  · unfold vxx Mode.vxx Mode.angle
    fun_prop
  · exact Finset.sum_congr rfl fun i _ => by rw [Mode.z,Mode.z,(p i).sp]
  · exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => (p i).v_p (p j) t
  · exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => (p i).vx_p (p j) t

theorem heat (t s x : ℝ) : HasDerivAt (fun y => u p y s x) (uxx p t s x) t :=
  HasDerivAt.fun_sum (A := fun i y => (p i).u y s x) fun i _ => (p i).heat t s x

theorem second (t s x : ℝ) : HasDerivAt (fun y => uxx p y s x) (u4 p t s x) t :=
  HasDerivAt.fun_sum (A := fun i y => (p i).uxx y s x) fun i _ => (p i).second t s x

theorem biharmonic (t s x : ℝ) : HasDerivAt (fun y => u p t y x) (-u4 p t s x) s := by
  rw [u4,← Finset.sum_neg_distrib]
  exact HasDerivAt.fun_sum (A := fun i y => (p i).u t y x) fun i _ => (p i).biharmonic t s x

theorem backward (t x : ℝ) : HasDerivAt (fun y => v p y x)
    (-vxx p t x + 2 * u p t 0 x ^ 2 + 2 * z p t x * ux p t 0 x) t := by
  have h (i j : ι) := (p i).v_t (p j) t x
  have e := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i y => ∑ j, (p i).v (p j) y x)
    (A' := fun i => ∑ j, (-(p i).vxx (p j) t x +
      2 * (p i).u t 0 x * (p j).u t 0 x + (p i).z t x * (p j).ux t 0 x +
      (p i).ux t 0 x * (p j).z t x))
    (fun i _ => HasDerivAt.fun_sum (A := fun j y => (p i).v (p j) y x)
      (fun j _ => h i j))
  refine e.congr_deriv ?_
  simp only [Finset.sum_add_distrib,Finset.sum_neg_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,vxx,u,z,ux]
  ring

end Profile

end

section

open MeasureTheory Real
open scoped Interval

namespace Profile

variable {ι : Type*} [Fintype ι] (p : ι → Mode)

/-- Existence of the full two-time evolution for every finite profile.
Frequencies may repeat and each term has an independent phase. -/
def cell : Cell where
  L := 2*π
  pos := by positivity
  u := u p
  ux := ux p
  uxx := uxx p
  uxxx := uxxx p
  u4 := u4 p
  z := z p
  v := v p
  vx := vx p
  vxx := vxx p
  spatial t s _ _ := spatial p t s
  slice t _ := slice p t
  heat t s _ _ x := heat p t s x
  second t s _ _ x := second p t s x
  biharmonic t s _ _ x := biharmonic p t s x
  backward t _ x := backward p t x
  cu := by unfold u Mode.u Mode.amp Mode.angle; fun_prop
  cx := by unfold ux Mode.ux Mode.amp Mode.angle; fun_prop
  cxx := by unfold uxx Mode.uxx Mode.amp Mode.angle; fun_prop
  c4 := by unfold u4 Mode.u4 Mode.amp Mode.angle; fun_prop
  cz := by unfold z Mode.z Mode.amp Mode.angle; fun_prop
  cv := by unfold v Mode.v Mode.b Mode.amp Mode.angle; fun_prop
  cvxx := by unfold vxx Mode.vxx Mode.b Mode.amp Mode.angle; fun_prop
  C := bound p
  nonneg := (off_nn p).trans (cap p)
  bu := bu p
  bxx := bxx p
  b4 := b4 p
  bv := bv p

theorem realization (x : ℝ) :
    graph p 0 0 x = ∑ i, (p i).a * cos ((p i).w * x + (p i).θ) ∧
    HasDerivAt (graph p 0 0) ((cell p).z 0 x) x ∧
    HasDerivAt ((cell p).z 0) ((cell p).u 0 0 x) x :=
  ⟨initial p x,graph_x p 0 x,(slice p 0).dz x⟩

end Profile

end

end MigrationGeometry.Drift
