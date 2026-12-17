import LengthGrowth.Scale.Chart

/-! Conversion from an arbitrary unit-period parameter. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Scale
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Coordinates with a fixed parameter of period one. The speed can
depend on time and position. For material labels v is zero. -/
structure Family (V : Type*) where
  p : ℝ → Arc V
  g : ℝ → ℝ → ℝ
  gt : ℝ → ℝ → ℝ
  vq : ℝ → ℝ → ℝ
  Tt : ℝ → ℝ → V
  Kt : ℝ → ℝ → V

namespace Family
variable (f : Family V)

def pos (t : ℝ) := undo f.g t
def ds (t : ℝ) := walk f.gt t

def arc (t : ℝ) : Arc V where
  X := fun s => (f.p t).X (f.pos t s)
  T := fun s => (f.p t).T (f.pos t s)
  K := fun s => (f.p t).K (f.pos t s)
  W := fun s => (f.p t).W (f.pos t s)
  F := fun s => (f.p t).F (f.pos t s)
  F₁ := fun s => (f.p t).F₁ (f.pos t s)
  F₂ := fun s => (f.p t).F₂ (f.pos t s)
  v := fun s => (f.p t).v (f.pos t s) - f.ds t (f.pos t s)

def motion : Motion V where
  p := f.arc
  L := fun t => walk f.g t 1
  Lt := fun t => f.ds t 1
  Tt := fun t s => f.Tt t (f.pos t s) - f.ds t (f.pos t s) • (f.arc t).K s
  Kt := fun t s => f.Kt t (f.pos t s) - f.ds t (f.pos t s) • (f.arc t).Ks s
  vs := fun t s => (f.vq t (f.pos t s)-f.gt t (f.pos t s))/f.g t (f.pos t s)

/-- Length measured directly from the position map. -/
def length (t : ℝ) := ∫ x in (0:ℝ)..1, ‖deriv (f.p t).X x‖
def energy (t : ℝ) := ∫ x in (0:ℝ)..1, (f.p t).e x * ‖deriv (f.p t).X x‖

end Family

structure Immersion (p : Arc V) (g : ℝ → ℝ) : Prop where
  close : Function.Periodic p.X 1
  unit : ∀ x, ‖p.T x‖ = 1
  Xq : ∀ x, HasDerivAt p.X (g x • p.T x) x
  Tq : ∀ x, HasDerivAt p.T (g x • p.K x) x
  Kq : ∀ x, HasDerivAt p.K (g x • p.Ks x) x
  Wq : ∀ x, HasDerivAt p.W (g x • p.F x) x
  Fq : ∀ x, HasDerivAt p.F (g x • p.F₁ x) x
  Fq₁ : ∀ x, HasDerivAt p.F₁ (g x • p.F₂ x) x

/-- The velocity prescribed below is the free elastic velocity with
optional tangential reparametrization. There are no evolution
equations assumed for curvature, length or energy. -/
structure Solution (f : Family V) (S : ℝ) : Prop where
  time : 0 < S
  chart : Chart f.g
  slice : ∀ t ∈ Icc 0 S, Immersion (f.p t) (f.g t)
  cgt : Joint f.gt
  cX : Joint (fun t => (f.p t).X)
  cT : Joint (fun t => (f.p t).T)
  cK : Joint (fun t => (f.p t).K)
  cW : Joint (fun t => (f.p t).W)
  cF : Joint (fun t => (f.p t).F)
  cF₁ : Joint (fun t => (f.p t).F₁)
  cF₂ : Joint (fun t => (f.p t).F₂)
  cv : Joint (fun t => (f.p t).v)
  ctT : Joint f.Tt
  ctK : Joint f.Kt
  vq : ∀ t ∈ Ioo 0 S, ∀ x, HasDerivAt (f.p t).v (f.vq t x) x
  gt : ∀ t ∈ Ioo 0 S, ∀ x, HasDerivAt (fun u => f.g u x) (f.gt t x) t
  tT : ∀ t ∈ Ioo 0 S, ∀ x, HasDerivAt (fun u => (f.p u).T x) (f.Tt t x) t
  tK : ∀ t ∈ Ioo 0 S, ∀ x, HasDerivAt (fun u => (f.p u).K x) (f.Kt t x) t
  law : ∀ t ∈ Ioo 0 S, ∀ x, HasDerivAt (fun u => (f.p u).X x) ((f.p t).Xv x) t

theorem Chart.arc_deriv {g : ℝ → ℝ → ℝ} (h : Chart g) {t : ℝ} {X Y : ℝ → V}
    (d : ∀ x, HasDerivAt X (g t x • Y x) x) (s : ℝ) :
    HasDerivAt (fun y => X (undo g t y)) (Y (undo g t s)) s := by
  apply ((d _).scomp s (h.du t s)).congr_deriv
  exact inv_smul_smul₀ (h.pos ..).ne' _

namespace Solution
variable {f : Family V} {S : ℝ} (h : Solution f S)
include h

theorem coordinates {t : ℝ} (ht : t ∈ Icc 0 S) :
    Curve (f.arc t) (f.motion.L t) := by
  have a := h.slice t ht
  constructor
  · exact h.chart.length t
  · exact fun _ => a.unit _
  · intro x
    simp only [Family.arc,Family.pos,Family.motion,h.chart.undo_lap,a.close _]
  · exact h.chart.arc_deriv (Y:=(f.p t).T) a.Xq
  · exact h.chart.arc_deriv (Y:=(f.p t).K) a.Tq
  · exact h.chart.arc_deriv (Y:=(f.p t).Ks) a.Kq
  · exact h.chart.arc_deriv (Y:=(f.p t).F) a.Wq
  · exact h.chart.arc_deriv (Y:=(f.p t).F₁) a.Fq
  · exact h.chart.arc_deriv (Y:=(f.p t).F₂) a.Fq₁
  · exact (right h.cF₂ t).comp (right h.chart.cu t)

end Solution

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Solution
variable {f : Family V} {S : ℝ} (h : Solution f S)
include h

theorem pull {G : Type*} [TopologicalSpace G] {X : ℝ → ℝ → G} (cx : Joint X) :
    Joint (fun t s => X t (f.pos t s)) :=
  cx.comp (continuous_fst.prodMk h.chart.cu)

theorem cKs : Joint (fun t => (f.p t).Ks) :=
  h.cW.sub ((((h.cK.norm.pow 2).div_const 2).const_mul (3:ℝ)).smul h.cT)

theorem time_chart [CompleteSpace V] {t : ℝ} (ht : t ∈ Ioo 0 S)
    {X Y : ℝ → ℝ → V} (cy : Joint Y)
    (dq : ∀ u ∈ Ioo 0 S, ∀ x, HasDerivAt (X u) (f.g u x • Y u x) x)
    {v : ℝ → V} (dt : ∀ x, HasDerivAt (fun u => X u x) (v x) t) (s : ℝ) :
    HasDerivAt (fun u => X u (f.pos u s))
      (v (f.pos t s)-f.ds t (f.pos t s) • Y t (f.pos t s)) t := by
  let i := f.pos t s
  have tr := trace (L:=fun u => f.pos u s) (f:=X) (g:=fun u x => f.g u x • Y u x)
    ht (left h.chart.cu s) (h.chart.inverse_t ht h.cgt h.gt s) (h.chart.c.smul cy)
    dq (df:=dt i)
  apply tr.congr_deriv
  dsimp only [Family.pos,Family.ds,i]
  rw [smul_smul,div_mul_cancel₀ _ (h.chart.pos _ _).ne',neg_smul,sub_eq_add_neg]

theorem lift [CompleteSpace V] : Flow f.motion S := by
  constructor
  · exact h.time
  · exact fun _ ht => h.coordinates ht
  · exact left (cwalk h.chart.c) 1
  · exact fun _ ht => h.chart.dt ht h.cgt h.gt 1
  · exact h.pull h.cX
  · exact h.pull h.cT
  · exact h.pull h.cK
  · exact h.pull h.cW
  · exact h.pull h.cF
  · exact h.pull h.cF₁
  · exact h.pull h.cF₂
  · exact h.pull (X:=fun t x => (f.p t).v x-f.ds t x) (h.cv.sub (cwalk h.cgt))
  · exact h.pull (X:=fun t x => f.Tt t x-f.ds t x • (f.p t).K x)
      (h.ctT.sub ((cwalk h.cgt).smul h.cK))
  · exact h.pull (X:=fun t x => f.Kt t x-f.ds t x • (f.p t).Ks x)
      (h.ctK.sub ((cwalk h.cgt).smul h.cKs))
  · intro t ht s
    let i := f.pos t s
    have j : HasDerivAt (f.ds t) (f.gt t i) i :=
      intervalIntegral.integral_hasDerivAt_right ((right h.cgt t).intervalIntegrable ..)
        ((right h.cgt t).stronglyMeasurableAtFilter _ _) (right h.cgt t).continuousAt
    have k := ((h.vq t ht i).sub j).comp s (h.chart.du t s)
    apply k.congr_deriv
    exact (div_eq_mul_inv _ _).symm
  · intro t ht s
    exact h.time_chart ht (X:=fun t => (f.p t).T) h.cK
      (fun _ u => (h.slice _ (Ioo_subset_Icc_self u)).Tq) (h.tT t ht) s
  · intro t ht s
    exact h.time_chart ht (X:=fun t => (f.p t).K) h.cKs
      (fun _ u => (h.slice _ (Ioo_subset_Icc_self u)).Kq) (h.tK t ht) s
  · intro t ht s
    have k := h.time_chart ht (X:=fun t => (f.p t).X) h.cT
      (fun _ u => (h.slice _ (Ioo_subset_Icc_self u)).Xq) (h.law t ht) s
    apply k.congr_deriv
    dsimp only [Arc.Xv,Family.arc,Family.motion]
    module

end Solution

end

end LengthGrowth.Scale
