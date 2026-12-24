import SolitonClassification.Excess.SignedOffset
import SolitonClassification.Excess.StraightLoad

/-! # Selection of a signed frozen orbit at a radial departure -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Excess

section

open Spiral Spiral.Frame
variable {p v : Vector4} {s t a b c r q : ℝ}

variable {α : Type} {l : Filter α}
open Metric

variable {σ : ℝ} {z : ℝ → Vector4}

variable {A B u y : ℕ → ℝ} {w : ℕ → ℝ → Vector4}

variable {φ : ℕ → ℕ} {ε : ℝ}

variable {S : ℝ} {f : ℕ → ℝ}

/-- Slow time is arclength divided by the reference radius. The fast time
unit is the square of the small parameter in these coordinates. -/
structure Layer where
  d : ℝ
  a : ℝ
  b : ℝ
  dp : 0<d
  z : ℝ → Vector4
  cont : Continuous z
  ode : ∀ s, Solves (driven (d^2*a) (d^2*b)) (fun x => z (s+d^2*x))

namespace Layer
variable (l : Layer)

def zoom (s x : ℝ) := l.z (s+l.d^2*x)
def size (t : ℝ) := ‖l.z t-Spiral.axis‖
def weight (t : ℝ) := l.d^2*mag (l.z t)

@[simp] theorem zoom_zero (s : ℝ) : l.zoom s 0=l.z s := by simp [zoom]
theorem size_c : Continuous l.size := (l.cont.sub continuous_const).norm

end Layer

variable {Z : ℕ → Layer}

def ρ : ℝ := 1/10^9
theorem ρ_pos : 0<ρ := by unfold ρ; norm_num

structure Front (Z : ℕ → Layer) (S : ℝ) : Prop where
  span : 0<S
  small : S≤ρ/2
  scale : Tendsto (fun n => (Z n).d) atTop (𝓝 0)
  dilation : Tendsto (fun n => (Z n).a) atTop (𝓝 1)
  vanishes : Tendsto (fun n => (Z n).b) atTop (𝓝 0)
  normal : ∀ t ∈ Ico (-S) 0, Tendsto (fun n => (Z n.1).z n.2 2) (focus t) (𝓝 0)
  axial : ∀ t ∈ Ico (-S) 0, Tendsto (fun n => (Z n.1).z n.2 3) (focus t) (𝓝 (1+t))
  unit : Tendsto (fun n => lengthSq ((Z n.1).z n.2)) (focus 0) (𝓝 1)
  wave : ∀ t ∈ Ioc 0 S, ∃ c>0, Tendsto (fun n => (Z n).weight t) atTop (𝓝 c)

namespace Front
variable (e : Front Z S)
include e

theorem sub (u : Tendsto φ atTop atTop) : Front (Z ∘ φ) S :=
  ⟨e.span,e.small,e.scale.comp u,e.dilation.comp u,e.vanishes.comp u,
    fun t h => (e.normal t h).comp ((u.comp tendsto_fst).prodMk tendsto_snd),
    fun t h => (e.axial t h).comp ((u.comp tendsto_fst).prodMk tendsto_snd),
    e.unit.comp ((u.comp tendsto_fst).prodMk tendsto_snd),
    fun t h => by obtain ⟨c,i,j⟩ := e.wave t h; exact ⟨c,i,j.comp u⟩⟩

theorem fade_a : Tendsto (fun n => (Z n).d^2*(Z n).a) atTop (𝓝 0) := by
  simpa using (e.scale.pow 2).mul e.dilation

theorem fade_b : Tendsto (fun n => (Z n).d^2*(Z n).b) atTop (𝓝 0) := by
  simpa using (e.scale.pow 2).mul e.vanishes

theorem straight (i : t ∈ Ico (-S) 0) (j : Tendsto f atTop (𝓝 t)) :
    Tendsto (fun n => (Z n).z (f n)) atTop (𝓝 ![0,0,0,1+t]) := by
  have g (x : ℝ) : Tendsto (fun n => (n.1,f n.1+(Z n.1).d^2*n.2)) (focus x) (focus t) := by
    have k := (j.comp (tendsto_fst (g:=𝓝 x))).add
      (((e.scale.pow 2).comp tendsto_fst).mul tendsto_snd)
    rw [zero_pow (by decide : 2≠0),zero_mul,add_zero] at k
    exact tendsto_fst.prodMk k
  have a : StraightLoad (fun n => (Z n).zoom (f n))
      (fun n => (Z n).d^2*(Z n).a) (fun n => (Z n).d^2*(Z n).b) (1+t) :=
    ⟨fun n => (Z n).ode _,e.fade_a,e.fade_b,by
      have s := e.small; unfold ρ at s; linarith [i.1],
      fun x => (e.normal _ i).comp (g x), fun x => (e.axial _ i).comp (g x)⟩
  simpa using a.full

theorem inside (i : t ∈ Ico (-S) 0) (j : Tendsto f atTop (𝓝 t)) :
    ∀ᶠ n in atTop, (Z n).size (f n)<ρ := by
  apply ((e.straight i j).sub_const Spiral.axis).norm.eventually_lt_const
  apply lt_of_le_of_lt _ (lt_of_le_of_lt e.small (by linarith [ρ_pos]))
  rw [pi_norm_le_iff_of_nonneg e.span.le]
  intro k
  fin_cases k <;> simp [Spiral.axis] <;> first | exact e.span.le | exact abs_le.mpr ⟨i.1,i.2.le.trans e.span.le⟩

end Front

end

/-! ## First contact with a fixed small sphere in the fast coordinates -/

section

open Spiral Spiral.Frame
variable {p v : Vector4} {s t a b c r q : ℝ}

variable {α : Type} {l : Filter α}
open Metric

variable {σ : ℝ} {z : ℝ → Vector4}

variable {A B u y : ℕ → ℝ} {w : ℕ → ℝ → Vector4}

variable {φ : ℕ → ℕ} {ε : ℝ}

variable {S : ℝ} {f : ℕ → ℝ}

variable {Z : ℕ → Layer} {d : Layer}

structure Hit (d : Layer) (S t : ℝ) : Prop where
  interval : t ∈ Icc (-S) S
  onSphere : d.size t=ρ
  before : ∀ s ∈ Ico (-S) t, d.size s<ρ

theorem Hit.closed (h : Hit d S t) {s} (i : s ∈ Icc (-S) t) : d.size s ≤ ρ := by
  rcases i.2.eq_or_lt with l|l
  · rw [l,h.onSphere]
  exact (h.before s ⟨i.1,l⟩).le

theorem hit_exists (m : 0<S) (i : d.size (-S)<ρ) (j : ρ < d.size S) :
    ∃ t, Hit d S t := by
  have k := (isCompact_Icc (a:=-S) (b:=S)).inter_right (isClosed_eq d.size_c (continuous_const (y:=ρ)))
  have a : -S≤S := by linarith
  obtain ⟨p,f,w⟩ := intermediate_value_Icc a d.size_c.continuousOn ⟨i.le,j.le⟩
  obtain ⟨t,⟨r,y⟩,g⟩ := k.exists_isLeast ⟨p,f,w⟩
  refine ⟨t,r,y,?_⟩
  rintro s ⟨u,v⟩
  by_contra! e
  obtain ⟨x,⟨l,h⟩,q⟩ := intermediate_value_Icc u d.size_c.continuousOn ⟨i.le,e⟩
  exact (lt_of_le_of_lt h v).not_ge (g ⟨⟨l,h.trans (v.le.trans r.2)⟩,q⟩)

namespace Front
variable (e : Front Z S)
include e

theorem outside (i : t ∈ Ioc 0 S) :
    ∀ᶠ n in atTop, ρ < (Z n).size t := by
  obtain ⟨c,a,b⟩ := e.wave _ i
  obtain ⟨M,h⟩ := (isCompact_closedBall Spiral.axis ρ).bddAbove_image mag_c.continuousOn
  have w := (e.scale.pow 2).mul_const M
  rw [zero_pow (by decide : 2≠0),zero_mul] at w
  filter_upwards [w.eventually_lt b a] with n q
  by_contra! r
  have j : (Z n).z t ∈ Metric.closedBall Spiral.axis ρ := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact r
  exact q.not_ge (mul_le_mul_of_nonneg_left (h (mem_image_of_mem _ j)) (sq_nonneg _))

theorem contact : ∀ᶠ n in atTop, ∃ t, Hit (Z n) S t := by
  have t := e.span
  filter_upwards [e.inside (t:=-S) ⟨le_rfl,neg_lt_zero.mpr t⟩ tendsto_const_nhds,
    e.outside (t:=S) ⟨t,le_rfl⟩] with n i j
  exact hit_exists t i j

end Front

end

/-! ## The first boundary contact converges to the slow transition -/

section

open Spiral Spiral.Frame
variable {p v : Vector4} {s t a b c r q : ℝ}

variable {α : Type} {l : Filter α}
open Metric

variable {σ : ℝ} {z : ℝ → Vector4}

variable {A B u y : ℕ → ℝ} {w : ℕ → ℝ → Vector4}

variable {φ : ℕ → ℕ} {ε : ℝ}

variable {S : ℝ} {f : ℕ → ℝ}

variable {Z : ℕ → Layer} {d : Layer}

namespace Front
variable (e : Front Z S)
include e

theorem approach (g : ∀ᶠ n in atTop, Hit (Z n) S (f n)) :
    Tendsto f atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    by_contra h
    rw [not_eventually] at h
    obtain ⟨y,u,j⟩ := frequently_iff_seq_forall.mp (h.and_eventually g)
    obtain ⟨t,i,ψ,k,m⟩ := (isCompact_Icc (a:=-S) (b:=a)).tendsto_subseq
      (x:=f ∘ y) (fun n => ⟨(j n).2.interval.1,le_of_not_gt (j n).1⟩)
    have b := (e.sub (u.comp k.tendsto_atTop)).inside ⟨i.1,i.2.trans_lt ha⟩ m
    obtain ⟨n,l⟩ := b.exists
    exact l.ne (j (ψ n)).2.onSphere
  · intro a ha
    have b := e.outside (t:=min S (a/2)) ⟨lt_min e.span (by linarith),min_le_left _ _⟩
    filter_upwards [g,b] with n i j
    by_contra! m
    have y : min S (a/2) ∈ Icc (-S) (f n) := by
      have := e.span
      exact ⟨le_min (by linarith) (by linarith), (min_le_right _ _).trans (by linarith)⟩
    exact j.not_ge (i.closed y)

theorem pick :
    ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧ ∀ᶠ n in atTop, Hit (Z n) S (f n) := by
  obtain ⟨N,h⟩ := e.contact.exists_forall_of_atTop
  choose! f i using h
  have j : ∀ᶠ n in atTop, Hit (Z n) S (f n) := eventually_atTop.mpr ⟨N,i⟩
  exact ⟨f,e.approach j,j⟩

end Front

structure Marked (Z : ℕ → Layer) (S : ℝ) (f : ℕ → ℝ) (p : Vector4) : Prop extends
    Front Z S where
  center : Tendsto f atTop (𝓝 0)
  hit : ∀ᶠ n in atTop, Hit (Z n) S (f n)
  seed : Tendsto (fun n => (Z n).z (f n)) atTop (𝓝 p)

theorem Front.marked (e : Front Z S) :
    ∃ φ, StrictMono φ ∧ ∃ f p, Marked (Z ∘ φ) S f p := by
  obtain ⟨f,c,i⟩ := e.pick
  have a : ∀ᶠ n in atTop, (Z n).z (f n) ∈ Metric.sphere Spiral.axis ρ := by
    filter_upwards [i] with n j
    rw [Metric.mem_sphere,dist_eq_norm]
    exact j.onSphere
  obtain ⟨p,_,φ,u,l⟩ := (isCompact_sphere _ _).tendsto_subseq' a.frequently
  have h := u.tendsto_atTop
  exact ⟨φ,u,f ∘ φ,p,e.sub h,c.comp h,h.eventually i,l⟩

end

/-! ## Every such transition selects one of the two signed frozen offsets -/

section

open Spiral Spiral.Frame
variable {p v : Vector4} {s t a b c r q : ℝ}

variable {α : Type} {l : Filter α}
open Metric

variable {σ : ℝ} {z : ℝ → Vector4}

variable {A B u y : ℕ → ℝ} {w : ℕ → ℝ → Vector4}

variable {φ : ℕ → ℕ} {ε : ℝ}

variable {S : ℝ} {f : ℕ → ℝ}

variable {Z : ℕ → Layer} {d : Layer}

namespace Marked
variable (e : Marked Z S f p)
include e

theorem sub (u : Tendsto φ atTop atTop) : Marked (Z ∘ φ) S (f ∘ φ) p :=
  ⟨e.toFront.sub u,e.center.comp u,u.eventually e.hit,e.seed.comp u⟩

theorem zoom {x : ℕ → ℝ} (g : Tendsto x atTop (𝓝 t)) :
    Tendsto (fun n => (Z n).zoom (f n) (x n)) atTop (𝓝 (ice p t)) := by
  apply fast_limit (f:=fun n => (Z n).zoom (f n))
    (fun n => (Z n).ode (f n)) e.fade_a e.fade_b _ g
  simpa using e.seed

theorem value (t : ℝ) :
    Tendsto (fun n => (Z n).zoom (f n) t) atTop (𝓝 (ice p t)) :=
  e.zoom tendsto_const_nhds

theorem bound (h : t≤0) : ‖ice p t-Spiral.axis‖≤ρ := by
  have i := e.center.add ((e.scale.pow 2).mul_const t)
  rw [zero_pow (by decide : 2≠0),zero_mul,add_zero] at i
  apply le_of_tendsto ((e.value t).sub_const Spiral.axis).norm
  filter_upwards [e.hit,i.eventually_const_lt (neg_lt_zero.mpr e.span)] with n v r
  exact v.closed ⟨r.le,add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (sq_nonneg _) h)⟩

theorem calm : Calm p := by
  have h := e.unit.comp (tendsto_id.prodMk e.center)
  have u := tendsto_nhds_unique ((length_c.tendsto p).comp e.seed) h
  exact quiet u fun t i => (e.bound i).trans (by unfold ρ;norm_num)

theorem nontrivial : p≠Spiral.axis := by
  have s : ‖p-Spiral.axis‖=ρ := by
    apply tendsto_nhds_unique (e.seed.sub_const Spiral.axis).norm
    apply tendsto_const_nhds.congr'
    filter_upwards [e.hit] with n g
    exact g.onSphere.symm
  intro i
  rw [i,sub_self,norm_zero] at s
  exact ρ_pos.ne s

theorem sign : ∃ σ, Signed σ p := either_side e.calm e.nontrivial

end Marked

/-- Both limits are iterated. No uniformity in unbounded fast time
is assumed in the passage to the frozen orbit. -/
theorem Front.frozen (e : Front Z S) :
    ∃ φ, StrictMono φ ∧ ∃ f p σ, Marked (Z ∘ φ) S f p ∧ Signed σ p ∧
      Tendsto (fun t => drop (ice p t)) atTop atTop ∧
      Tendsto (fun t => impact (ice p t)) atTop (𝓝 (σ*Cf)) := by
  obtain ⟨φ,i,f,p,j⟩ := e.marked
  obtain ⟨σ,g⟩ := j.sign
  exact ⟨φ,i,f,p,σ,j,g,g.growth,g.offset⟩

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.Front.straight
#print axioms ClosedSimilarity.Limits.Excess.Front.contact
#print axioms ClosedSimilarity.Limits.Excess.Front.marked
#print axioms ClosedSimilarity.Limits.Excess.Marked.calm
#print axioms ClosedSimilarity.Limits.Excess.Marked.sign
#print axioms ClosedSimilarity.Limits.Excess.Front.frozen
