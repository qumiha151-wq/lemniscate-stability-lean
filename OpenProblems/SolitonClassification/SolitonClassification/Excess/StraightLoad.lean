import SolitonClassification.Excess.FrozenRest
import SolitonClassification.Limits.SlowLimit

/-! # Decay of the fast curvature and slope from radial support convergence -/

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

def jetSize (p : Vector4) : ℝ := |p 0|+|p 1|

def rescale (r : ℝ) (p : Vector4) : Vector4 :=
  ![r*p 0,r^2*p 1,r^3*p 2,r^3*p 3]

def rescaled (r : ℝ) (z : ℝ → Vector4) (t : ℝ) := rescale r (z (r*t))

theorem shrink {ε : ℝ} (i : 0≤ε) (e : ε≤jetSize p) :
    ∃ r ∈ Icc (0:ℝ) 1, |r*p 0| + |r^2*p 1|=ε := by
  have c : Continuous (fun r : ℝ => |r*p 0| + |r^2*p 1|) := by fun_prop
  exact intermediate_value_Icc zero_le_one c.continuousOn
    (show ε ∈ Icc (|0*p 0|+|(0:ℝ)^2*p 1|) (|1*p 0|+|(1:ℝ)^2*p 1|) from
    ⟨by simpa using i,by simpa [jetSize] using e⟩)

theorem rescale_ode (e : Solves (driven a b) z) (r : ℝ) :
    Solves (driven (r^4*a) (r^4*b)) (rescaled r z) := by
  intro t
  have d := fun i => (hasDerivAt_pi.mp (e (r*t)) i).comp t (hasDerivAt_const_mul r)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · apply ((d 0).const_mul r).congr_deriv
    simp [driven,rescaled,rescale]; ring
  · apply ((d 1).const_mul (r^2)).congr_deriv
    simp [driven,rescaled,rescale]; ring
  · apply ((d 2).const_mul (r^3)).congr_deriv
    simp [driven,rescaled,rescale]; ring
  · apply ((d 3).const_mul (r^3)).congr_deriv
    simp [driven,rescaled,rescale]; ring

theorem fast_limit {f : α → ℝ → Vector4} {a b x : α → ℝ}
    (d : ∀ n, Solves (driven (a n) (b n)) (f n))
    (i : Tendsto a l (𝓝 0)) (j : Tendsto b l (𝓝 0))
    (e : Tendsto (fun n => f n 0) l (𝓝 p)) (g : Tendsto x l (𝓝 t)) :
    Tendsto (fun n => f n (x n)) l (𝓝 (ice p t)) := by
  apply ((travel_c.tendsto ((0,0,p),t)).comp
    ((i.prodMk_nhds (j.prodMk_nhds e)).prodMk_nhds g)).congr
  exact fun n => congrFun (unique (d n) rfl).symm _

theorem fast_focus {w : ℕ → ℝ → Vector4}
    (d : ∀ n, Solves (driven (A n) (B n)) (w n))
    (i : Tendsto A atTop (𝓝 0)) (j : Tendsto B atTop (𝓝 0))
    (e : Tendsto (fun n => w n 0) atTop (𝓝 p)) (t : ℝ) :
    Tendsto (fun n => w n.1 n.2) (focus t) (𝓝 (ice p t)) :=
  fast_limit (fun n : ℕ × ℝ => d n.1)
    (i.comp tendsto_fst) (j.comp tendsto_fst) (e.comp tendsto_fst) tendsto_snd

theorem deriv_pass {f : ℕ → ℝ → ℝ} {g : ℕ × ℝ → ℝ}
    (i : ∀ t, Tendsto (fun n => f n t) atTop (𝓝 c))
    (j : ∀ n t, HasDerivAt (f n) (g (n,t)) t)
    (k : Tendsto g (focus t) (𝓝 r)) : r=0 := by
  have a := derivative_limit (f:=fun n x => (f n x:ℂ)) (F:=fun _ => (c:ℂ))
    (fun x => (i x).ofReal) (Eventually.of_forall fun n => (j n.1 n.2).ofReal_comp) k.ofReal
  exact Complex.ofReal_eq_zero.mp (a.unique (hasDerivAt_const t (c:ℂ)))

end

/-! ## Constancy of the support projection kills curvature at every finer scale -/

section

open Spiral Spiral.Frame
variable {p v : Vector4} {s t a b c r q : ℝ}

variable {α : Type} {l : Filter α}
open Metric

variable {σ : ℝ} {z : ℝ → Vector4}

variable {A B u y : ℕ → ℝ} {w : ℕ → ℝ → Vector4}

variable {φ : ℕ → ℕ} {ε : ℝ}

structure StraightLoad (w : ℕ → ℝ → Vector4) (A B : ℕ → ℝ) (c : ℝ) : Prop where
  ode : ∀ n, Solves (driven (A n) (B n)) (w n)
  left : Tendsto A atTop (𝓝 0)
  right : Tendsto B atTop (𝓝 0)
  pos : 0<c
  normal : ∀ t, Tendsto (fun n => w n.1 n.2 2) (focus t) (𝓝 0)
  axial : ∀ t, Tendsto (fun n => w n.1 n.2 3) (focus t) (𝓝 c)

namespace StraightLoad
variable (e : StraightLoad w A B c)
include e

theorem sub (h : Tendsto φ atTop atTop) :
    StraightLoad (w ∘ φ) (A ∘ φ) (B ∘ φ) c :=
  ⟨fun n => e.ode (φ n),e.left.comp h,e.right.comp h,e.pos,
    fun t => (e.normal t).comp ((h.comp tendsto_fst).prodMk tendsto_snd),
    fun t => (e.axial t).comp ((h.comp tendsto_fst).prodMk tendsto_snd)⟩

theorem small_bend (g : Tendsto u atTop (𝓝 r))
    (h : Tendsto (fun n => rescale (u n) (w n 0)) atTop (𝓝 p)) :
    p 0=0 ∧ p 1=0 := by
  have z : Tendsto (fun n => rescaled (u n) (w n) 0) atTop (𝓝 p) := by
    simpa only [rescaled,mul_zero] using h
  have d := fun n => rescale_ode (e.ode n) (u n)
  have a := (g.pow 4).mul e.left
  have b := (g.pow 4).mul e.right
  rw [mul_zero] at a b
  have l (t : ℝ) := fast_focus d a b z t
  have k (t : ℝ) : ice p t 0=0 := by
    have v : Tendsto (fun n => (n.1,u n.1*n.2)) (focus t) (focus (r*t)) :=
      tendsto_fst.prodMk ((g.comp tendsto_fst).mul tendsto_snd)
    have i := (e.axial _).comp v
    have j := ((g.mul e.right).comp (tendsto_fst (g:=𝓝 t))).sub
      ((tendsto_pi_nhds.mp (l t) 0).mul i)
    have o : r*0-ice p t 0*c=0 := by
      apply deriv_pass (f:=fun n x => w n (u n*x) 2)
        (fun x => (e.normal _).comp (tendsto_id.prodMk (g.mul_const x))) _ j
      intro n x
      apply ((hasDerivAt_pi.mp (e.ode n _) 2).comp x (hasDerivAt_const_mul (u n))).congr_deriv
      simp [rescaled,rescale,driven]
      ring
    rw [mul_zero,zero_sub,neg_eq_zero] at o
    exact (mul_eq_zero.mp o).resolve_right e.pos.ne'
  have i := (ice_k p 0).unique ((hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall k))
  simpa using And.intro (k 0) i

end StraightLoad

end

/-! ## A uniform shrinking argument without an a priori estimate on the stress -/

section

open Spiral Spiral.Frame
variable {p v : Vector4} {s t a b c r q : ℝ}

variable {α : Type} {l : Filter α}
open Metric

variable {σ : ℝ} {z : ℝ → Vector4}

variable {A B u y : ℕ → ℝ} {w : ℕ → ℝ → Vector4}

variable {φ : ℕ → ℕ} {ε : ℝ}

theorem jet_zero {δ : ℝ} (hn : δ>0) (e : StraightLoad w A B c)
    (h : ∀ n, δ ≤ jetSize (w n 0)) : False := by
  choose l i g using fun n => shrink hn.le (h n)
  let f := fun n => (l n,l n*w n 0 0,l n^2*w n 0 1)
  have m (n : ℕ) : f n ∈ Icc (0:ℝ) 1 ×ˢ Icc (-δ) δ ×ˢ Icc (-δ) δ := by
    refine ⟨i n,abs_le.mp ?_,abs_le.mp ?_⟩
    · exact (le_add_of_nonneg_right (abs_nonneg _)).trans_eq (g n)
    · exact (le_add_of_nonneg_left (abs_nonneg _)).trans_eq (g n)
  obtain ⟨⟨r,x,y⟩,_,ψ,v,b⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).tendsto_subseq m
  have j := e.sub v.tendsto_atTop
  have s : Tendsto (l ∘ ψ) atTop (𝓝 r) := b.fst_nhds
  have q : Tendsto (fun n => rescale ((l ∘ ψ) n) ((w ∘ ψ) n 0))
      atTop (𝓝 ![x,y,0,r^3*c]) := by
    rw [tendsto_pi_nhds]
    intro k
    fin_cases k
    · exact b.snd_nhds.fst_nhds
    · exact b.snd_nhds.snd_nhds
    · have z := (s.pow 3).mul ((j.normal 0).comp (at_focus 0))
      rw [mul_zero] at z
      exact z
    · exact (s.pow 3).mul ((j.axial 0).comp (at_focus 0))
  obtain ⟨k,t⟩ := j.small_bend s q
  change x=0 at k
  change y=0 at t
  have a : |x|+|y|=δ := tendsto_nhds_unique (b.snd_nhds.fst_nhds.abs.add b.snd_nhds.snd_nhds.abs)
    (tendsto_const_nhds.congr fun n => (g (ψ n)).symm)
  rw [k,t,abs_zero,zero_add] at a
  exact hn.ne a

theorem StraightLoad.flat (e : StraightLoad w A B c) :
    Tendsto (fun n => jetSize (w n 0)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ i
  by_contra h
  rw [not_eventually] at h
  obtain ⟨φ,j,k⟩ := frequently_iff_seq_forall.mp h
  apply jet_zero i (e.sub j)
  intro n
  have a := not_lt.mp (k n)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by unfold jetSize; positivity : 0≤jetSize _)] at a
  exact a

theorem StraightLoad.full (e : StraightLoad w A B c) :
    Tendsto (fun n => w n 0) atTop (𝓝 ![0,0,0,c]) := by
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · refine (tendsto_zero_iff_abs_tendsto_zero _).mpr (squeeze_zero (fun n => abs_nonneg _)
      (fun n => le_add_of_nonneg_right (abs_nonneg _)) e.flat)
  · refine (tendsto_zero_iff_abs_tendsto_zero _).mpr (squeeze_zero (fun n => abs_nonneg _)
      (fun n => le_add_of_nonneg_left (abs_nonneg _)) e.flat)
  · exact (e.normal 0).comp (at_focus 0)
  · exact (e.axial 0).comp (at_focus 0)

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.rescale_ode
#print axioms ClosedSimilarity.Limits.Excess.fast_focus
#print axioms ClosedSimilarity.Limits.Excess.StraightLoad.small_bend
#print axioms ClosedSimilarity.Limits.Excess.StraightLoad.full
