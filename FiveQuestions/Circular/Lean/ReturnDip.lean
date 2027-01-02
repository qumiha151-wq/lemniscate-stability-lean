module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! The identical circular ends impose a curvature excursion below -3/4.
No integrability, rate of approach, or symmetry of the orbit is assumed. -/
public noncomputable section
open Filter Topology Set
namespace FiveQuestions.ReturnDip

def flux (b : ℝ) (k v F G : ℝ → ℝ) (x : ℝ) : ℝ :=
  -4 * (k x*k x/2*G x - v x*F x - b*k x) + 2*G x - 2*v x

def cost (k F : ℝ → ℝ) (x : ℝ) : ℝ :=
  (2*F x - (k x+1)/2)^2 + (k x - 1)^2*(k x + 3/4)

structure Orbit (b : ℝ) (k v F G : ℝ → ℝ) : Prop where
  k' : ∀ x, HasDerivAt k (v x) x
  v' : ∀ x, HasDerivAt v (F x - k x^3/2) x
  F' : ∀ x, HasDerivAt F (k x*G x - b) x
  G' : ∀ x, HasDerivAt G (1/2 - k x*F x) x

structure CircularEnd (l : Filter ℝ) (b : ℝ) (k v F G : ℝ → ℝ) : Prop where
  hk : Tendsto k l (𝓝 1)
  hv : Tendsto v l (𝓝 0)
  hF : Tendsto F l (𝓝 (1/2))
  hG : Tendsto G l (𝓝 b)

variable {b : ℝ} {k v F G : ℝ → ℝ}

theorem flux_deriv (h : Orbit b k v F G) (x : ℝ) :
    HasDerivAt (flux b k v F G) (cost k F x) x := by
  have a := h.k' x
  have c := h.v' x
  have d := h.F' x
  have g := h.G' x
  have e := ((((((a.mul a).div_const 2).mul g).sub (c.mul d)).sub
      (a.const_mul b)).const_mul (-4) |>.add (g.const_mul 2)).sub (c.const_mul 2)
  unfold flux cost
  convert e using 1 <;> first | rfl | (simp only [Pi.mul_apply]; ring)

theorem flux_limit {l : Filter ℝ} (h : CircularEnd l b k v F G) :
    Tendsto (flux b k v F G) l (𝓝 (4*b)) := by
  have ha := ((((((h.hk.mul h.hk).div_const 2).mul h.hG).sub
    (h.hv.mul h.hF)).sub (h.hk.const_mul b)).const_mul (-4) |>.add
    (h.hG.const_mul 2)).sub (h.hv.const_mul 2)
  unfold flux
  convert ha using 2
  ring

theorem nonnegative {x : ℝ} (h : -(3/4) ≤ k x) : 0 ≤ cost k F x :=
  add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (by linarith))

theorem rigid_point {x : ℝ} (h : -(3/4) < k x) (hc : cost k F x = 0) :
    k x = 1 := by
  by_contra hn
  have hs := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
    (show 0 < k x+3/4 by linarith)
  unfold cost at hc
  linarith only [hs,hc,sq_nonneg (2*F x - (k x+1)/2)]

theorem dip (h : Orbit b k v F G)
    (hl : CircularEnd atBot b k v F G) (hr : CircularEnd atTop b k v F G)
    (hn : ∃ x, k x ≠ 1) : ∃ x, k x < -(3/4) := by
  by_contra! hb
  have hm : Monotone (flux b k v F G) :=
    monotone_of_hasDerivAt_nonneg (flux_deriv h) (fun x => nonnegative (hb x))
  have hf : flux b k v F G = fun _ => 4*b := by
    funext x
    exact le_antisymm (hm.ge_of_tendsto (flux_limit hr) x)
      (hm.le_of_tendsto (flux_limit hl) x)
  have hc (x : ℝ) : cost k F x = 0 := by
    have ha := flux_deriv h x
    rw [hf] at ha
    exact ha.unique (hasDerivAt_const x (4*b))
  obtain ⟨x,hx⟩ := hn
  have hx0 : k x ≤ 0 := by
    by_contra! hx1
    exact hx (rigid_point (by linarith) (hc x))
  obtain ⟨y,hxy,hy⟩ := ((eventually_ge_atTop x).and
    (hr.hk.eventually (Ioi_mem_nhds (show (0:ℝ) < 1 by exact zero_lt_one)))).exists
  have ht : Continuous k := continuous_iff_continuousAt.mpr
    fun t => (h.k' t).continuousAt
  obtain ⟨z,_,hz⟩ := intermediate_value_Icc hxy ht.continuousOn
    (show (0:ℝ) ∈ Icc (k x) (k y) from ⟨hx0,le_of_lt hy⟩)
  have he := rigid_point (by linarith : -(3/4) < k z) (hc z)
  linarith

theorem hyperbolic (t : ℝ) :
    7/16 ≤ t^4 - 5/2*t^2 + 2 := by
  nlinarith only [sq_nonneg (t^2-5/4)]

#print axioms flux_deriv
#print axioms flux_limit
#print axioms nonnegative
#print axioms rigid_point
#print axioms dip
#print axioms hyperbolic
end FiveQuestions.ReturnDip
